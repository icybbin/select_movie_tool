#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""找片推薦工具每月自動更新。

放喺 repo 根目錄（同 movies.json、index.html、README.md 同層）運行：
    python update_movies.py

做四件事：
1. 用 Wikidata SPARQL 搵產地香港、上映日期 2020 年或之後嘅電影，
   同現有片庫對照（IMDb 編號優先，其次片名加年份），缺嘅新增。
2. 下載 IMDb title.ratings，按 IMDb 編號更新現有片同新片嘅評分／評分人數。
3. 如果環境變數 TMDB_API_KEY 有值，用 TMDB 官方 API 按 IMDb 編號幫
   新片同未有海報嘅片補官方海報（只存 poster_path，顯示時加圖片前綴）；
   冇 key 就跳過海報步驟，照常更新。
4. 更新 index.html 同 README.md 入面嘅總片數。

安全機制：任何外部來源攞唔到、驗證失敗（總數減少、id 唔連續、JSON 無效）
或者 movies.json 超過 26 MB，就唔寫任何檔案，以非零狀態退出。
冇新片、冇評分變化又冇新海報就唔改檔案。所有中文用 OpenCC s2hk 轉繁體。
海報只接受官方戲院海報（TMDB／維基百科 infobox）；每月更新唔會用
Wikidata P18／Commons 圖片做海報，新片冇官方海報就留空，顯示漸變色塊。
加海報唔會令 movies.json 超過 24,850,000 字節（GitHub 網頁上傳限 25 MB）。
唯一外部依賴係 OpenCC（pip install opencc-python-reimplemented），其餘用標準庫。
"""
import collections
import csv
import gzip
import hashlib
import io
import json
import os
import re
import sys
import threading
import time
import urllib.error
import urllib.parse
import urllib.request
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from opencc import OpenCC

BASE = Path(__file__).resolve().parent
MOVIES_PATH = BASE / "movies.json"
INDEX_PATH = BASE / "index.html"
README_PATH = BASE / "README.md"
MAX_SIZE = 26_000_000
# 加海報嘅大小上限：GitHub 網頁上傳限 25 MB，留餘地
POSTER_SIZE_CAP = 24_850_000
# 每月更新每次最多 query 幾多部片嘅海報（控制 Actions 運行時間，
# 填滿大小預算會更早停；未查嘅下個月再查）
TMDB_QUERY_CAP = 4000
TMDB_RATE_PER_SEC = 15
USER_AGENT = "MovieToolUpdater/1.0 (github.com/icybbin/select_movie_tool)"

cc = OpenCC("s2hk")


def T(value):
    """簡體轉繁體（OpenCC s2hk，香港繁體）。"""
    return cc.convert(value) if isinstance(value, str) else value


GENRE_ZH = {
    "Action": "動作", "Adventure": "冒險", "Animation": "動畫", "Biography": "傳記",
    "Comedy": "喜劇", "Crime": "犯罪", "Documentary": "紀錄", "Drama": "劇情",
    "Family": "家庭", "Fantasy": "奇幻", "History": "歷史", "Horror": "恐怖",
    "Music": "音樂", "Musical": "音樂", "Mystery": "懸疑", "Romance": "愛情",
    "Sci-Fi": "科幻", "Sport": "體育", "Thriller": "懸疑", "War": "戰爭",
    "Western": "西部", "News": "新聞",
}
WD_GENRE = {
    "drama film": "Drama", "comedy film": "Comedy", "comedy drama": "Comedy",
    "crime film": "Crime", "thriller film": "Thriller",
    "crime thriller film": "Thriller", "action film": "Action",
    "horror film": "Horror", "documentary film": "Documentary",
    "historical film": "History", "romance film": "Romance",
    "fantasy film": "Fantasy", "family drama": "Family",
    "biographical film": "Biography", "animated film": "Animation",
    "psychological film": "Thriller", "political thriller film": "Thriller",
    "sport film": "Sport", "erotic film": "Drama",
    "LGBTQ-related film": "Drama", "lesbian-related film": "Drama",
    "nature documentary": "Documentary", "short film": "Drama",
}
BRAIN = {
    "Action": 25, "Adventure": 30, "Animation": 20, "Biography": 45, "Comedy": 15,
    "Crime": 75, "Documentary": 50, "Drama": 40, "Family": 15, "Fantasy": 30,
    "History": 50, "Horror": 65, "Music": 20, "Musical": 20, "Mystery": 90,
    "Romance": 20, "Sci-Fi": 80, "Sport": 25, "Thriller": 85, "War": 55,
    "Western": 35, "News": 50,
}
def derive_moods(genres_zh, brain, rating):
    """心情推導（2026-12-11 收緊版，同片庫現有 moods 規則一致）。

    relax：喜劇／家庭／動畫／音樂／冒險／奇幻，而且唔含恐怖／犯罪／戰爭／懸疑
    laugh：喜劇
    heal：家庭／動畫／音樂，或劇情而且唔含犯罪／恐怖／懸疑／動作／戰爭／科幻／西部／喜劇
    cry：劇情／愛情／家庭其中一個，唔含犯罪／恐怖／懸疑／動作／科幻／戰爭／西部，
         而且評分 7.0 或以上（嚴格規則，避免所有劇情片都入）
    brain：燒腦值 >=55 而且含懸疑／科幻／犯罪，或燒腦值 >=45 而且含紀錄／歷史／傳記
    thrill：恐怖／動作／戰爭／西部／體育，或懸疑而且唔係喜劇
    romance：愛情
    全部唔中就 ['any']。
    """
    g = set(genres_zh)
    r = rating or 0
    out = []
    if g & {"喜劇", "家庭", "動畫", "音樂", "冒險", "奇幻"} and not g & {"恐怖", "犯罪", "戰爭", "懸疑"}:
        out.append("relax")
    if "喜劇" in g:
        out.append("laugh")
    if g & {"家庭", "動畫", "音樂"} or (
            "劇情" in g and not g & {"犯罪", "恐怖", "懸疑", "動作", "戰爭", "科幻", "西部", "喜劇"}):
        out.append("heal")
    if (g & {"劇情", "愛情", "家庭"}
            and not g & {"犯罪", "恐怖", "懸疑", "動作", "科幻", "戰爭", "西部"}
            and r >= 7.0):
        out.append("cry")
    if (brain >= 55 and g & {"懸疑", "科幻", "犯罪"}) or (
            brain >= 45 and g & {"紀錄", "歷史", "傳記"}):
        out.append("brain")
    if g & {"恐怖", "動作", "戰爭", "西部", "體育"} or ("懸疑" in g and "喜劇" not in g):
        out.append("thrill")
    if "愛情" in g:
        out.append("romance")
    return out or ["any"]


WITH = {
    "Family": ["family", "solo", "partner"], "Animation": ["family", "solo", "partner"],
    "Romance": ["partner", "solo"], "Comedy": ["friends", "solo", "family"],
    "Action": ["friends", "solo"], "Horror": ["friends", "solo"],
    "Thriller": ["friends", "solo"], "Mystery": ["friends", "solo"],
    "Crime": ["friends", "solo"], "Sci-Fi": ["solo", "friends", "partner"],
    "Drama": ["solo", "partner", "family"], "Fantasy": ["solo", "friends", "family"],
    "Adventure": ["solo", "friends", "family"], "Music": ["solo", "partner", "friends"],
    "Musical": ["solo", "partner", "friends"], "Biography": ["solo", "friends", "partner"],
    "Documentary": ["solo", "friends"], "History": ["solo", "friends"],
    "War": ["solo", "friends"], "Western": ["solo", "friends"],
    "Sport": ["friends", "solo", "family"], "News": ["solo", "friends"],
}
PALETTE = [
    "#0284c7", "#0369a1", "#065f46", "#075985", "#0e7490", "#0ea5e9", "#0f766e",
    "#111111", "#111827", "#14532d", "#15803d", "#166534", "#1c1917", "#1e3a5f",
    "#1e40af", "#2563eb", "#27272a", "#312e81", "#334155", "#365314", "#44403c",
    "#475569", "#4d7c0f", "#57534e", "#6d28d9", "#713f12", "#7c2d12", "#7c3aed",
    "#881337", "#b45309", "#b91c1c", "#be185d", "#ca8a04", "#db2777", "#dc2626",
    "#ea580c", "#f59e0b",
]
COUNTRY_FIX = {
    "中华人民共和国": "中國", "中華人民共和國": "中國",
    "中华民国": "台灣", "中華民國": "台灣",
    "新加坡": "星加坡", "英国": "英國", "美国": "美國",
    "德国": "德國", "法国": "法國", "荷兰": "荷蘭",
    "秘鲁": "秘魯", "马来西亚": "馬來西亞",
}
CJK = re.compile(r"[\u4e00-\u9fff]")


def fail(message):
    print(f"錯誤：{message}，冇寫入任何檔案。", file=sys.stderr)
    sys.exit(1)


def http_get(url, timeout=120):
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        return resp.read()


def sparql(query):
    """Wikidata SPARQL（POST）。失敗重試，兩個 endpoint 輪住試。"""
    body = urllib.parse.urlencode({"query": query, "format": "json"}).encode()
    last_error = None
    for attempt in range(4):
        for host in ("query.wikidata.org", "query-main.wikidata.org"):
            req = urllib.request.Request(
                f"https://{host}/sparql", data=body,
                headers={
                    "User-Agent": USER_AGENT,
                    "Accept": "application/sparql-results+json",
                    "Content-Type": "application/x-www-form-urlencoded",
                },
            )
            try:
                with urllib.request.urlopen(req, timeout=120) as resp:
                    return json.load(resp)
            except Exception as exc:  # noqa: BLE001 - 要捕捉所有網絡錯誤再重試
                last_error = exc
        if attempt < 3:
            time.sleep(65)  # Wikidata 現時限流約每分鐘一次查詢
    raise RuntimeError(f"Wikidata SPARQL 查詢失敗：{last_error}")


def fetch_hk_candidates():
    """產地香港、上映日期 2020 年或之後嘅 Wikidata 項目。"""
    query = """
SELECT ?item ?imdb ?date ?duration
  (GROUP_CONCAT(DISTINCT ?countryLabel; separator="|") AS ?countries)
  (GROUP_CONCAT(DISTINCT ?genreLabel; separator="|") AS ?genres)
  (SAMPLE(?labelHk) AS ?hk) (SAMPLE(?labelTw) AS ?tw)
  (SAMPLE(?labelZh) AS ?zh) (SAMPLE(?labelYue) AS ?yue)
  (SAMPLE(?labelEn) AS ?en)
WHERE {
  ?item wdt:P495 wd:Q8646.
  ?item wdt:P577 ?date.
  FILTER(?date >= "2020-01-01T00:00:00Z"^^xsd:dateTime)
  OPTIONAL { ?item wdt:P345 ?imdb. }
  OPTIONAL { ?item wdt:P2047 ?duration. }
  OPTIONAL { ?item wdt:P495 ?country. ?country rdfs:label ?countryLabel.
             FILTER(LANG(?countryLabel)="zh-hk" || LANG(?countryLabel)="zh") }
  OPTIONAL { ?item wdt:P136 ?genre. ?genre rdfs:label ?genreLabel.
             FILTER(LANG(?genreLabel)="en") }
  OPTIONAL { ?item rdfs:label ?labelHk. FILTER(LANG(?labelHk)="zh-hk") }
  OPTIONAL { ?item rdfs:label ?labelTw. FILTER(LANG(?labelTw)="zh-tw") }
  OPTIONAL { ?item rdfs:label ?labelZh. FILTER(LANG(?labelZh)="zh") }
  OPTIONAL { ?item rdfs:label ?labelYue. FILTER(LANG(?labelYue)="yue") }
  OPTIONAL { ?item rdfs:label ?labelEn. FILTER(LANG(?labelEn)="en") }
}
GROUP BY ?item ?imdb ?date ?duration
ORDER BY ?date
"""
    result = sparql(query)
    rows = [{k: v["value"] for k, v in b.items()}
            for b in result["results"]["bindings"]]
    by_item = {}
    for row in rows:  # 同一項目多個上映日期，取最早
        if row["item"] not in by_item or row["date"] < by_item[row["item"]]["date"]:
            by_item[row["item"]] = row
    return list(by_item.values())


def fetch_instances(candidates):
    """查每個項目嘅 instance of（P31），用嚟剔走玩具／遊戲／電視節目等非電影。"""
    if not candidates:
        return {}
    items = " ".join("wd:" + r["item"].rsplit("/", 1)[-1] for r in candidates)
    query = f"""
SELECT ?item (GROUP_CONCAT(DISTINCT ?instLabel; separator="|") AS ?instances)
WHERE {{
  VALUES ?item {{ {items} }}
  OPTIONAL {{ ?item wdt:P31 ?inst. ?inst rdfs:label ?instLabel.
             FILTER(LANG(?instLabel)="en") }}
}} GROUP BY ?item
"""
    result = sparql(query)
    return {
        b["item"]["value"]: b.get("instances", {}).get("value", "")
        for b in result["results"]["bindings"]
    }


def download_imdb_tsv(url, wanted_tconsts):
    """下載 IMDb gz TSV，只保留 wanted_tconsts 嘅行。"""
    raw = http_get(url, timeout=300)
    found = {}
    with gzip.GzipFile(fileobj=io.BytesIO(raw)) as gz:
        text = io.TextIOWrapper(gz, encoding="utf-8", newline="")
        for row in csv.DictReader(text, delimiter="\t"):
            if row["tconst"] in wanted_tconsts:
                found[row["tconst"]] = row
    return found


def clean_title(title):
    title = re.sub(r"\s*\((電影|紀錄片|电影)\)\s*$", "", title.strip())
    return T(title)


def union(lists):
    out = []
    for lst in lists:
        for item in lst:
            if item not in out:
                out.append(item)
    return out


def build_record(row, basics, rating, next_id):
    raw_title = row.get("hk") or row.get("tw") or row.get("zh") or row.get("yue")
    title = clean_title(raw_title) if raw_title else (
        basics.get("primaryTitle") or row.get("en"))
    if not title:
        return None, False
    # 冇 IMDb 編號又冇中文名嘅項目多數係重複／變體記錄，唔加入
    if not row.get("imdb") and not CJK.search(title):
        return None, False
    year = int(row["date"][:4])

    genres_en = []
    if basics.get("genres") and basics["genres"] != "\\N":
        genres_en = [g for g in basics["genres"].split(",") if g in GENRE_ZH]
    if not genres_en and row.get("genres"):
        for genre in row["genres"].split("|"):
            mapped = WD_GENRE.get(genre.strip())
            if mapped and mapped not in genres_en:
                genres_en.append(mapped)
    if not genres_en:
        genres_en = ["Drama"]
    genres = []
    for genre in genres_en:
        if GENRE_ZH[genre] not in genres:
            genres.append(GENRE_ZH[genre])

    dur = None
    if row.get("duration"):
        try:
            dur = int(float(row["duration"]))
        except ValueError:
            dur = None
    if not dur and basics.get("runtimeMinutes") not in (None, "\\N"):
        dur = int(basics["runtimeMinutes"])
    dur_estimated = False
    if not dur:
        dur = 100  # 中性估值，摘要會講明
        dur_estimated = True
    if dur < 40:
        return None, False  # 短片唔加入（現有片庫最短約 43 分鐘）

    countries = []
    for country in (row.get("countries") or "香港").split("|"):
        country = COUNTRY_FIX.get(country.strip(), T(country.strip()))
        if country and country not in countries:
            countries.append(country)
    if "香港" not in countries:
        countries.insert(0, "香港")
    countries = ["香港"] + [c for c in countries if c != "香港"]
    if len(countries) == 1:
        lang = "廣東話"
    elif "中國" in countries or "台灣" in countries:
        lang = "國語"
    else:
        lang = "廣東話"

    brain = round(sum(BRAIN[g] for g in genres_en) / len(genres_en))
    moods = derive_moods(genres, brain, float(rating["averageRating"]) if rating else None)
    with_ = union([WITH[g] for g in genres_en])
    order = ["solo", "partner", "friends", "family"]
    with_ = sorted(with_, key=lambda x: order.index(x) if x in order else 9)

    desc = f"{year}年{'、'.join(genres)}片"
    if rating:
        desc += (f"，IMDb {float(rating['averageRating']):.1f}分"
                 f"（{int(rating['numVotes']):,}人評分）")
    record = {
        "id": next_id, "title": title, "year": year, "dur": dur,
        "genres": genres, "lang": lang, "region": " / ".join(countries),
        "brain": brain, "moods": moods, "with": with_,
        "color": PALETTE[int(hashlib.md5(title.encode()).hexdigest(), 16) % len(PALETTE)],
        "desc": desc, "src": "wikidata",
    }
    en = row.get("en") or basics.get("primaryTitle")
    if en and en != title:
        record["en"] = en
    if row.get("imdb"):
        record["tconst"] = row["imdb"]
    if rating:
        record["rating"] = float(rating["averageRating"])
        record["votes"] = int(rating["numVotes"])
        record["rating_src"] = "IMDb"
    if row.get("genres") and ("LGBTQ" in row["genres"] or "lesbian" in row["genres"]):
        record["lgbtq"] = True
    # 海報只接受官方戲院海報（TMDB／維基百科 infobox）。Wikidata P18／Commons
    # 多數係演員相、劇照、首映相或展覽相，唔可以當海報；新片留空顯示色塊。
    # 之後 fill_tmdb_posters() 會用 TMDB 官方 API 補（有 TMDB_API_KEY 先做）。
    return record, dur_estimated


_tmdb_rate_lock = threading.Lock()
_tmdb_next_slot = [0.0]


def _tmdb_wait_slot():
    with _tmdb_rate_lock:
        now = time.monotonic()
        slot = max(now, _tmdb_next_slot[0])
        _tmdb_next_slot[0] = slot + 1.0 / TMDB_RATE_PER_SEC
    delay = slot - now
    if delay > 0:
        time.sleep(delay)


def tmdb_find_poster(tconst, api_key):
    """用 TMDB /find 按 IMDb 編號攞官方海報 poster_path。

    回傳 path 字串、None（TMDB 冇呢部片或冇海報），失敗拋出例外。
    """
    url = ("https://api.themoviedb.org/3/find/" + urllib.parse.quote(tconst)
           + "?external_source=imdb_id&api_key=" + urllib.parse.quote(api_key))
    backoff = 2.0
    for attempt in range(5):
        _tmdb_wait_slot()
        request = urllib.request.Request(
            url, headers={"Accept": "application/json", "User-Agent": USER_AGENT})
        try:
            with urllib.request.urlopen(request, timeout=30) as response:
                data = json.loads(response.read().decode("utf-8"))
            results = data.get("movie_results") or []
            if not results:
                return None
            return results[0].get("poster_path") or None
        except urllib.error.HTTPError as exc:
            if exc.code == 429 and attempt < 4:
                retry_after = exc.headers.get("Retry-After") if exc.headers else None
                wait = float(retry_after) if retry_after and retry_after.isdigit() else backoff
                time.sleep(min(wait, 60))
                backoff *= 2
                continue
            if exc.code in (500, 502, 503, 504) and attempt < 3:
                time.sleep(backoff)
                backoff *= 2
                continue
            raise
        except (urllib.error.URLError, TimeoutError, ConnectionError):
            if attempt < 3:
                time.sleep(backoff)
                backoff *= 2
                continue
            raise


def fill_tmdb_posters(movies, added_ids, current_size):
    """用 TMDB 官方 API 幫未有海報嘅片補官方海報（只存 path）。

    新片優先，其餘按評分人數由高至低；加到 movies.json 接近
    POSTER_SIZE_CAP 就停。冇 TMDB_API_KEY 就跳過。海報係 best-effort：
    TMDB 出錯只會停低海報步驟，唔會令成個更新失敗。
    回傳新增海報數量。
    """
    api_key = os.environ.get("TMDB_API_KEY", "").strip()
    if not api_key:
        print("冇 TMDB_API_KEY，跳過海報步驟。")
        return 0
    budget = POSTER_SIZE_CAP - current_size
    if budget <= 0:
        print(f"movies.json 已達海報大小上限（{current_size:,} 字節），跳過海報步驟。")
        return 0
    targets = [m for m in movies if m.get("tconst") and not m.get("poster")]
    targets.sort(key=lambda m: (m["id"] not in added_ids, -(m.get("votes") or 0)))
    targets = targets[:TMDB_QUERY_CAP]
    if not targets:
        return 0
    print(f"用 TMDB 官方 API 補海報：查 {len(targets):,} 部（新片優先，其餘按評分人數），"
          f"大小預算 {budget:,} 字節")

    results = {}
    errors = 0
    with ThreadPoolExecutor(max_workers=16) as pool:
        futures = {pool.submit(tmdb_find_poster, m["tconst"], api_key): m
                   for m in targets}
        for future, movie in futures.items():
            try:
                results[movie["tconst"]] = future.result()
            except Exception as exc:  # noqa: BLE001
                errors += 1
                if errors <= 3:
                    print(f"TMDB 查詢錯誤 {movie['tconst']}：{exc}")
    if errors:
        print(f"TMDB 查詢失敗 {errors} 部，下次更新再試。")

    added_posters = 0
    no_poster = 0
    for movie in targets:  # 按優先次序寫入，填滿預算就停
        path = results.get(movie["tconst"])
        if not path:
            if movie["tconst"] in results:
                no_poster += 1
            continue
        cost = len((',"poster":"' + path + '"').encode("utf-8"))
        if cost > budget:
            break
        movie["poster"] = path
        budget -= cost
        added_posters += 1
    print(f"新增官方海報 {added_posters:,} 張（TMDB 冇海報 {no_poster:,} 部）")
    return added_posters


def main():
    try:
        movies = json.loads(MOVIES_PATH.read_text(encoding="utf-8"))
    except Exception as exc:  # noqa: BLE001
        fail(f"讀唔到 movies.json：{exc}")
    if not isinstance(movies, list) or not movies:
        fail("movies.json 唔係非空清單")
    old_total = len(movies)
    existing_tconsts = {m["tconst"] for m in movies if m.get("tconst")}
    existing_title_year = {(m["title"], m["year"]) for m in movies}

    try:
        candidates = fetch_hk_candidates()
        new_rows = []
        for row in candidates:
            if row.get("imdb") and row["imdb"] in existing_tconsts:
                continue
            raw_title = row.get("hk") or row.get("tw") or row.get("zh") or row.get("yue")
            if raw_title and (clean_title(raw_title), int(row["date"][:4])) in existing_title_year:
                continue
            new_rows.append(row)
        instances = fetch_instances(new_rows)
        new_rows = [r for r in new_rows if "film" in instances.get(r["item"], "")]
    except Exception as exc:  # noqa: BLE001
        fail(str(exc))

    wanted = existing_tconsts | {r["imdb"] for r in new_rows if r.get("imdb")}
    try:
        ratings = download_imdb_tsv(
            "https://datasets.imdbws.com/title.ratings.tsv.gz", wanted)
        basics = {}
        new_tconsts = {r["imdb"] for r in new_rows if r.get("imdb")}
        if new_tconsts:
            basics = download_imdb_tsv(
                "https://datasets.imdbws.com/title.basics.tsv.gz", new_tconsts)
    except Exception as exc:  # noqa: BLE001
        fail(f"下載 IMDb 數據失敗：{exc}")
    if not ratings:
        fail("IMDb title.ratings 冇任何對得上嘅記錄")

    # 更新現有片評分（有 IMDb 編號、IMDb 有評分先更新；
    # TMDB／豆瓣評分嘅片保留原來源評分，唔覆蓋）
    rating_changed = 0
    for movie in movies:
        if movie.get("rating_src") not in (None, "IMDb"):
            continue
        rating = ratings.get(movie.get("tconst"))
        if not rating:
            continue
        new_rating = float(rating["averageRating"])
        new_votes = int(rating["numVotes"])
        if movie.get("rating") != new_rating or movie.get("votes") != new_votes:
            movie["rating"] = new_rating
            movie["votes"] = new_votes
            movie["rating_src"] = "IMDb"
            # 事實式佔位簡介入面嘅評分一併更新
            if re.match(r"^\d{4}年", movie.get("desc", "")):
                movie["desc"] = re.sub(
                    r"，(IMDb|TMDB|豆瓣) [\d.]+分（[\d,]+人評分）$",
                    f"，IMDb {new_rating:.1f}分（{new_votes:,}人評分）",
                    movie["desc"],
                )
            rating_changed += 1

    # 新增港產片
    added = []
    dur_estimated = 0
    next_id = max(m["id"] for m in movies) + 1
    for row in sorted(new_rows, key=lambda r: (r["date"], r.get("hk") or r.get("en") or "")):
        record, estimated = build_record(
            row, basics.get(row.get("imdb"), {}),
            ratings.get(row.get("imdb")), next_id)
        if record is None:
            continue
        if record.get("tconst") in existing_tconsts:
            continue
        if (record["title"], record["year"]) in existing_title_year:
            continue
        added.append(record)
        existing_title_year.add((record["title"], record["year"]))
        if record.get("tconst"):
            existing_tconsts.add(record["tconst"])
        dur_estimated += 1 if estimated else 0
        next_id += 1
    movies.extend(added)
    new_total = len(movies)

    # 驗證
    if new_total < old_total:
        fail("總數減少")
    ids = [m["id"] for m in movies]
    if ids != list(range(1, new_total + 1)):
        fail("id 唔連續")
    payload = json.dumps(movies, ensure_ascii=False, separators=(",", ":"))
    size = len(payload.encode("utf-8"))

    # 補 TMDB 官方海報（有 TMDB_API_KEY 先做；只存 path，唔超過大小上限）
    posters_added = fill_tmdb_posters(
        movies, {m["id"] for m in added}, size)
    if posters_added:
        payload = json.dumps(movies, ensure_ascii=False, separators=(",", ":"))
        size = len(payload.encode("utf-8"))
    if size > MAX_SIZE:
        fail(f"movies.json 會超過 26 MB（{size:,} 字節）")
    try:
        json.loads(payload)
    except Exception as exc:  # noqa: BLE001
        fail(f"產生嘅 JSON 無效：{exc}")

    print(f"新增 {len(added)} 部港產片"
          + (f"：{'、'.join(m['title'] for m in added)}" if added else ""))
    if dur_estimated:
        print(f"其中 {dur_estimated} 部片長係中性估值（100 分鐘，來源冇片長資料）")
    print(f"評分更新 {rating_changed} 部")
    print(f"新增官方海報 {posters_added} 張")
    print(f"總數 {old_total:,} → {new_total:,} 部，movies.json {size:,} 字節")
    print(f"ADDED_COUNT={len(added)}")
    github_output = os.environ.get("GITHUB_OUTPUT")
    if github_output:
        with open(github_output, "a", encoding="utf-8") as fh:
            fh.write(f"added_count={len(added)}\n")
            fh.write(f"new_total={new_total}\n")

    if not added and not rating_changed and not posters_added:
        print("冇新片、冇評分變化又冇新海報，唔改檔案。")
        return

    # 更新 index.html／README.md 總片數（只換舊總數嘅寫法，唔改其他內容，
    # 用戶改短嘅 hero 主段落冇數字，唔會受影響）
    old_fmt, new_fmt = f"{old_total:,}", f"{new_total:,}"
    new_index = new_readme = None
    if old_fmt != new_fmt:
        if INDEX_PATH.exists():
            text = INDEX_PATH.read_text(encoding="utf-8")
            new_index = text.replace(old_fmt, new_fmt)
        if README_PATH.exists():
            text = README_PATH.read_text(encoding="utf-8")
            new_readme = text.replace(old_fmt, new_fmt)

    # 原子寫入：先寫暫存檔，再改名，避免寫到一半損壞
    tmp = MOVIES_PATH.with_suffix(".json.tmp")
    tmp.write_text(payload, encoding="utf-8")
    os.replace(tmp, MOVIES_PATH)
    if new_index is not None:
        INDEX_PATH.write_text(new_index, encoding="utf-8")
    if new_readme is not None:
        README_PATH.write_text(new_readme, encoding="utf-8")
    print("已寫入 movies.json" + ("、index.html、README.md" if new_index else ""))


if __name__ == "__main__":
    main()
