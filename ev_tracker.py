#!/usr/bin/env python3
"""
Icelandic Electric AWD SUV Daily Tracker (Full Buyer's Cockpit Edition)
-----------------------------------------------------------------------
Zero-dependency (Python 3.10+ stdlib) tracker that:
  1. Queries live Icelandic car portals per individual listing:
     - allirbilar.is  (aggregates Bílaland/BL, Brimborg, Hekla, Askja, Bílasölur, etc.)
     - notadir.is     (Askja Notaðir JSON API with exact registration month)
     - auto.is        (Private & extra dealer listings)
     - veldurafbil.is (Brand-new & EV-grant dealer prices in Iceland)
  2. Filters to pure electric, AWD, <= 24 months old, <= 50,000 km, sorted by
     budget tier (<= 6M Primary, 6M-8.5M Tentative) and personal priority
     (#1 Kia EV5 -> #2 Hyundai Ioniq 5 -> #3 VW ID.4 -> Untested).
  3. Tracks per-car price history & days on market in data/state.json (with
     automatic carryover if a portal transiently rate-limits so cars are never
     falsely reported as sold).
  4. Computes live new-price benchmark & % saved on every used/demo listing.
  5. Publishes a responsive mobile-first interactive web app (`docs/index.html`)
     with Star/Hide controls (localStorage), collapsible Icelandic monthly loan
     calculator, % saved pills, negotiation badges, and direct dealer links.
  6. Renders a crisp Retina PNG preview (`reports/daily_card.png`) and sends a
     clean ntfy.sh push notification that taps straight into the live web app.
"""

from __future__ import annotations

import argparse
import base64
import html
import http.cookiejar
import json
import os
import re
import shutil
import subprocess
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
from dataclasses import asdict, dataclass
from datetime import date, datetime, timezone
from pathlib import Path
from typing import Any

BASE_DIR = Path(__file__).resolve().parent
CONFIG_PATH = BASE_DIR / "config.json"
DATA_DIR = BASE_DIR / "data"
REPORTS_DIR = BASE_DIR / "reports"
DOCS_DIR = BASE_DIR / "docs"
STATE_PATH = DATA_DIR / "state.json"

HEADERS = {
    "User-Agent": (
        "Mozilla/5.0 (Windows NT 10.0; Win64; x64) "
        "AppleWebKit/537.36 (KHTML, like Gecko) "
        "Chrome/131.0.0.0 Safari/537.36"
    ),
    "Accept": "application/json, text/html, application/xhtml+xml, */*;q=0.8",
    "Accept-Language": "en-US,en;q=0.9,is;q=0.8",
}

AWD_MARKERS = re.compile(
    r"\b(?:awd|4wd|4x4|4motion|4matic|e-?4orce|quattro|dual\s*motor|fjórhjóladrif|80x|85x)\b",
    re.I,
)

ALLOWED_LISTING_DOMAINS = {
    "bilasolur.is",
    "www.bilasolur.is",
    "allirbilar.is",
    "www.allirbilar.is",
    "notadir.is",
    "www.notadir.is",
    "auto.is",
    "www.auto.is",
    "veldurafbil.is",
    "www.veldurafbil.is",
}

BILASOLUR_DEALERS = {
    "1": "Bílasala Reykjavíkur",
    "10": "Bílamiðstöðin",
    "19": "Bílaland (BL)",
    "25": "Brimborg",
    "48": "Hekla Notaðir",
    "71": "Netbílar.is",
    "81": "Askja Notaðir",
    "100": "Bílasala Akureyrar",
    "105": "Íslandsbílar",
    "114": "Heimsbílar",
    "148": "Askja Reykjanesbær",
}

MONTH_MAP = {
    "jan": 1, "feb": 2, "mar": 3, "apr": 4, "may": 5, "jun": 6,
    "jul": 7, "aug": 8, "sep": 9, "oct": 10, "nov": 11, "dec": 12,
}


@dataclass
class Listing:
    uid: str
    source: str
    category: str            # "used_demo" | "new_offer"
    model_group: str
    title: str
    year: int
    reg_month: int | None
    price_isk: int
    mileage_km: int | None
    dealer: str
    url: str
    listed_info: str = ""
    extra: str = ""
    tier: str = ""           # "primary" (<=6M) | "tentative" (6M-8.5M)
    image_url: str = ""


# ---------------------------------------------------------------------------
# HTTP helpers
# ---------------------------------------------------------------------------

def http_get(url: str, retries: int = 3, base_delay: float = 2.0) -> str:
    last_err: Exception | None = None
    for attempt in range(retries):
        try:
            req = urllib.request.Request(url, headers=HEADERS)
            with urllib.request.urlopen(req, timeout=20) as resp:
                return resp.read().decode("utf-8", errors="replace")
        except urllib.error.HTTPError as e:
            last_err = e
            if e.code == 429:
                retry_after = e.headers.get("Retry-After")
                wait = float(retry_after) if retry_after and retry_after.isdigit() else base_delay * (2 ** attempt)
                wait = min(wait, 25.0)
                print(f"[WARN] 429 rate limit on {url}; sleeping {wait:.1f}s...", file=sys.stderr)
                time.sleep(wait)
                continue
            raise
        except Exception as e:
            last_err = e
            time.sleep(base_delay * (attempt + 1))
    raise RuntimeError(f"Failed to fetch {url}: {last_err}")


def http_get_bytes(url: str, timeout: int = 12) -> tuple[bytes, str]:
    req = urllib.request.Request(url, headers=HEADERS)
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        raw = resp.read()
        ct = (resp.headers.get("Content-Type") or "image/jpeg").split(";")[0].strip()
        return raw, ct


def sync_local_thumbs(listings: list[Listing], cfg: dict[str, Any]) -> dict[str, str]:
    """
    Download & save car photos into docs/thumbs/<safe_uid>.jpg so GitHub Pages
    serves all thumbnails from the exact same origin (instant load, zero hotlink issues).
    Returns a map of uid -> relative path ('thumbs/<file>').
    """
    thumbs_dir = DOCS_DIR / "thumbs"
    thumbs_dir.mkdir(parents=True, exist_ok=True)
    meta_by_model = model_meta_map(cfg)
    uid_to_rel: dict[str, str] = {}
    keep_files: set[str] = set()

    for it in listings:
        safe = re.sub(r"[^a-zA-Z0-9_-]", "_", it.uid)
        fname = f"{safe}.jpg"
        fpath = thumbs_dir / fname
        fb = meta_by_model.get(it.model_group, {}).get("fallback_image", "")

        # Reuse cached file if already downloaded and valid (>2KB)
        if fpath.exists() and fpath.stat().st_size > 2000:
            uid_to_rel[it.uid] = f"thumbs/{fname}"
            keep_files.add(fname)
            continue

        for candidate in [it.image_url, fb]:
            if not candidate:
                continue
            try:
                raw, ct = http_get_bytes(candidate, timeout=12)
                if len(raw) < 1000 or not ct.startswith("image/"):
                    continue
                fpath.write_bytes(raw)
                uid_to_rel[it.uid] = f"thumbs/{fname}"
                keep_files.add(fname)
                break
            except Exception:
                continue

    # Clean up thumbnails of sold/removed cars to keep repo tiny
    for existing in thumbs_dir.glob("*.jpg"):
        if existing.name not in keep_files:
            try:
                existing.unlink()
            except Exception:
                pass

    return uid_to_rel


def fetch_image_data_uri(url: str, fallback_url: str = "", local_thumb: Path | None = None) -> str:
    if local_thumb and local_thumb.exists() and local_thumb.stat().st_size > 1000:
        b64 = base64.b64encode(local_thumb.read_bytes()).decode("ascii")
        return f"data:image/jpeg;base64,{b64}"
    for candidate in [url, fallback_url]:
        if not candidate:
            continue
        try:
            raw, ct = http_get_bytes(candidate, timeout=10)
            if len(raw) < 500 or not ct.startswith("image/"):
                continue
            b64 = base64.b64encode(raw).decode("ascii")
            return f"data:{ct};base64,{b64}"
        except Exception:
            continue
    return ""


def strip_tags(raw_html: str) -> str:
    text = re.sub(r"<[^>]+>", " ", raw_html)
    text = html.unescape(text)
    return re.sub(r"\s+", " ", text).strip()


def resolve_next_img_src(src: str, base_origin: str) -> str:
    src = html.unescape(src).strip()
    if not src or src.startswith("data:"):
        return ""
    if "/_next/image" in src:
        parsed = urllib.parse.urlparse(src)
        qs = urllib.parse.parse_qs(parsed.query)
        inner = (qs.get("url") or [""])[0]
        if inner:
            return inner if inner.startswith("http") else urllib.parse.urljoin(base_origin, inner)
    if src.startswith("//"):
        return "https:" + src
    if src.startswith("/"):
        return urllib.parse.urljoin(base_origin, src)
    return src


def is_trusted_listing_url(url: str) -> bool:
    try:
        parsed = urllib.parse.urlparse(url)
        return parsed.scheme == "https" and parsed.netloc.lower() in ALLOWED_LISTING_DOMAINS
    except Exception:
        return False


# ---------------------------------------------------------------------------
# Filtering, ranking, new-price savings & history helpers
# ---------------------------------------------------------------------------

def rolling_cutoff(max_age_months: int, today: date | None = None) -> tuple[int, int]:
    today = today or date.today()
    total_months = today.year * 12 + (today.month - 1) - max_age_months
    return total_months // 12, (total_months % 12) + 1


def passes_age_check(year: int, reg_month: int | None, max_age_months: int, today: date | None = None) -> bool:
    cut_y, cut_m = rolling_cutoff(max_age_months, today)
    if reg_month is not None and 1 <= reg_month <= 12:
        return (year, reg_month) >= (cut_y, cut_m)
    if cut_m == 1:
        return year >= cut_y
    return year >= cut_y + 1


def compile_exclusions(cfg: dict[str, Any]) -> list[re.Pattern[str]]:
    return [re.compile(p, re.I) for p in cfg.get("exclude_word_patterns", [])]


def model_meta_map(cfg: dict[str, Any]) -> dict[str, dict[str, Any]]:
    return {t["name"]: t for t in cfg.get("target_models", [])}


def model_priority(model_group: str, cfg: dict[str, Any]) -> int:
    return int(model_meta_map(cfg).get(model_group, {}).get("priority", 10))


def sort_by_priority(items: list[Listing], cfg: dict[str, Any]) -> list[Listing]:
    tier_rank = {"primary": 0, "tentative": 1}
    return sorted(
        items,
        key=lambda x: (
            tier_rank.get(x.tier, 9),
            model_priority(x.model_group, cfg),
            x.price_isk,
            x.mileage_km if x.mileage_km is not None else 999999,
        ),
    )


def match_target_model(
    text: str,
    cfg: dict[str, Any],
    exclusions: list[re.Pattern[str]],
    confirmed_awd: bool = False,
) -> str | None:
    for pat in exclusions:
        if pat.search(text):
            return None

    for target in cfg["target_models"]:
        if not any(re.search(p, text, re.I) for p in target["make_patterns"]):
            continue
        if not any(re.search(p, text, re.I) for p in target["model_patterns"]):
            continue
        req_awd = target.get("require_awd_markers")
        if req_awd and not confirmed_awd:
            if not any(re.search(p, text, re.I) for p in req_awd):
                return None
        if not confirmed_awd and not AWD_MARKERS.search(text):
            return None
        return target["name"]

    return None


def assign_tier(price_isk: int, cfg: dict[str, Any]) -> str | None:
    if price_isk <= 0:
        return None
    if price_isk <= cfg["primary_max_price_isk"]:
        return "primary"
    if price_isk <= cfg["tentative_max_price_isk"]:
        return "tentative"
    return None


def fmt_isk(amount: int) -> str:
    return f"{amount:,} ISK".replace(",", ".")


def fmt_isk_short(amount: int) -> str:
    return f"{amount / 1_000_000:.2f}M ISK"


def fmt_km(km: int | None) -> str:
    if km is None:
        return "N/A"
    if km == 0:
        return "0 km (New)"
    return f"{km:,} km".replace(",", ".")


def fmt_km_short(km: int | None) -> str:
    if km is None:
        return "Unlisted km"
    if km == 0:
        return "0 km"
    if km >= 1000:
        val = km / 1000
        return f"{val:.1f}k km" if km % 1000 >= 100 else f"{int(round(val))}k km"
    return f"{km} km"


def build_new_price_benchmarks(listings: list[Listing], cfg: dict[str, Any]) -> dict[str, int]:
    """Build model -> cheapest live new price map from veldurafbil.is, falling back to config.json."""
    benchmarks: dict[str, int] = {}
    for target in cfg.get("target_models", []):
        if target.get("new_price_isk"):
            benchmarks[target["name"]] = int(target["new_price_isk"])
    for it in listings:
        if it.category == "new_offer" and it.price_isk > 0:
            prev = benchmarks.get(it.model_group)
            if prev is None or it.price_isk < prev:
                benchmarks[it.model_group] = it.price_isk
    return benchmarks


def compute_savings(item: Listing, benchmarks: dict[str, int], cfg: dict[str, Any]) -> dict[str, Any]:
    """Compare a used/demo listing against its equivalent new price in Iceland."""
    if item.category == "new_offer":
        return {"new_price": item.price_isk, "saved_isk": 0, "saved_pct": 0.0, "label": ""}

    meta = model_meta_map(cfg).get(item.model_group, {})
    new_price = benchmarks.get(item.model_group, 0)
    # Check trim-specific new price (e.g., Smart #5 Summit, Ioniq 5 Calligraphy, Peugeot E-5008 GT)
    title_l = item.title.lower()
    for trim_kw, trim_price in (meta.get("trim_new_prices") or {}).items():
        if re.search(rf"\b{re.escape(trim_kw.lower())}\b", title_l):
            new_price = max(new_price, int(trim_price))
            break

    if not new_price or new_price <= 0:
        return {"new_price": 0, "saved_isk": 0, "saved_pct": 0.0, "label": ""}

    saved_isk = new_price - item.price_isk
    saved_pct = round((saved_isk / new_price) * 100.0, 1)
    if saved_isk >= 1_000_000:
        amt_txt = f"{saved_isk / 1_000_000:.2f}M"
    elif saved_isk > 0:
        amt_txt = f"{round(saved_isk / 1000)}k"
    else:
        amt_txt = "0"

    if saved_isk > 0:
        label = f"Save {amt_txt} (-{round(saved_pct)}%) vs {fmt_isk_short(new_price)} new"
    elif saved_isk == 0:
        label = f"Same as new ({fmt_isk_short(new_price)})"
    else:
        label = f"+{round(abs(saved_isk) / 1000)}k above new ({fmt_isk_short(new_price)})"

    return {
        "new_price": new_price,
        "saved_isk": saved_isk,
        "saved_pct": saved_pct,
        "label": label,
    }


def parse_listed_date(listed_info: str, today: date) -> date | None:
    """Parse dealer listing dates like 'Listed Oct 29' or 'Updated 2026-11-24'."""
    if not listed_info:
        return None
    m_iso = re.search(r"(20\d{2})-(\d{2})-(\d{2})", listed_info)
    if m_iso:
        try:
            return date(int(m_iso.group(1)), int(m_iso.group(2)), int(m_iso.group(3)))
        except ValueError:
            pass
    m_mon = re.search(r"Listed\s+([A-Za-z]{3})\s+(\d{1,2})", listed_info, re.I)
    if m_mon:
        mon = MONTH_MAP.get(m_mon.group(1).lower())
        day = int(m_mon.group(2))
        if mon:
            yr = today.year
            try:
                dt = date(yr, mon, day)
                if dt > today:
                    dt = date(yr - 1, mon, day)
                return dt
            except ValueError:
                pass
    return None


def update_history(
    prev_state: dict[str, Any],
    listings: list[Listing],
    run_date: str,
) -> dict[str, dict[str, Any]]:
    """Update persistent per-UID price history & first_seen date."""
    today = date.fromisoformat(run_date)
    history: dict[str, dict[str, Any]] = dict(prev_state.get("history", {}))

    for it in listings:
        entry = dict(history.get(it.uid) or {})
        listed_dt = parse_listed_date(it.listed_info, today)
        inferred_first = listed_dt.isoformat() if listed_dt else run_date

        if not entry:
            entry = {
                "first_seen": inferred_first,
                "tracked_since": run_date,
                "last_seen": run_date,
                "initial_price": it.price_isk,
                "min_price": it.price_isk,
                "max_price": it.price_isk,
                "price_history": [{"date": run_date, "price": it.price_isk}],
            }
        else:
            # If we discovered an earlier portal listing date, keep the earlier first_seen
            if listed_dt and entry.get("first_seen") and inferred_first < entry["first_seen"]:
                entry["first_seen"] = inferred_first
            entry["last_seen"] = run_date
            entry["min_price"] = min(int(entry.get("min_price", it.price_isk)), it.price_isk)
            entry["max_price"] = max(int(entry.get("max_price", it.price_isk)), it.price_isk)
            ph = list(entry.get("price_history") or [])
            if not ph or int(ph[-1]["price"]) != it.price_isk:
                ph.append({"date": run_date, "price": it.price_isk})
            entry["price_history"] = ph[-20:]

        history[it.uid] = entry

    return history


def listing_history_metrics(uid: str, price_isk: int, history: dict[str, dict[str, Any]], run_date: str) -> dict[str, Any]:
    today = date.fromisoformat(run_date)
    h = history.get(uid) or {}
    first_seen = h.get("first_seen") or run_date
    try:
        days_on_market = max(0, (today - date.fromisoformat(first_seen)).days)
    except ValueError:
        days_on_market = 0
    initial_price = int(h.get("initial_price") or price_isk)
    price_drop_isk = initial_price - price_isk  # positive means dropped
    return {
        "first_seen": first_seen,
        "days_on_market": days_on_market,
        "initial_price": initial_price,
        "price_drop_isk": price_drop_isk,
        "price_history": h.get("price_history") or [{"date": run_date, "price": price_isk}],
    }


# ---------------------------------------------------------------------------
# Source 0: bilasolur.is (Nationwide official Icelandic dealer network)
# ---------------------------------------------------------------------------

def fetch_bilasolur(cfg: dict[str, Any], exclusions: list[re.Pattern[str]]) -> tuple[list[Listing], list[str]]:
    """
    Submit the ASP.NET WebForms search on bilasolur.is (Electric + 4WD/AWD +
    year_from + price_to + mileage_to) with proper ASP.NET session CookieJar
    and full form defaults, follow the redirect to SearchResults.aspx?id=<GUID>,
    and parse all pages cleanly. Works reliably from cloud IPs (GitHub Actions)
    and covers BL/Bílaland, Brimborg, Hekla, Askja, Netbílar, Bílalíf, etc.
    """
    results: list[Listing] = []
    errors: list[str] = []
    cut_y, _ = rolling_cutoff(cfg["max_age_months"])
    year_from = str(cut_y)
    price_to_k = cfg["tentative_max_price_isk"] // 1000
    mileage_to_k = cfg["max_mileage_km"] // 1000
    max_km = cfg["max_mileage_km"]
    meta_by_model = model_meta_map(cfg)

    cj = http.cookiejar.CookieJar()
    opener = urllib.request.build_opener(urllib.request.HTTPCookieProcessor(cj))

    def open_url(url: str, data: bytes | None = None, extra_headers: dict[str, str] | None = None) -> tuple[str, str]:
        hdrs = dict(HEADERS)
        if extra_headers:
            hdrs.update(extra_headers)
        req = urllib.request.Request(url, data=data, method="POST" if data is not None else "GET", headers=hdrs)
        with opener.open(req, timeout=25) as resp:
            return resp.geturl(), resp.read().decode("utf-8", errors="replace")

    try:
        home_url, home_html = open_url("https://bilasolur.is/")
    except Exception as e:
        return [], [f"bilasolur.is home: {e}"]

    # Determine exact form action URL
    m_act = re.search(r'<form[^>]+id="aspnetForm"[^>]+action="([^"]+)"', home_html, re.I)
    post_url = urllib.parse.urljoin(home_url, html.unescape(m_act.group(1))) if m_act else "https://bilasolur.is/DefaultBilasolur.aspx"

    # Collect all hidden/text input defaults and select defaults from aspnetForm
    form_data: dict[str, str] = {}
    for inp in re.finditer(r"<input\b([^>]+)>", home_html, re.I):
        attrs = inp.group(1)
        m_name = re.search(r'\bname="([^"]+)"', attrs, re.I)
        if not m_name:
            continue
        name = html.unescape(m_name.group(1))
        m_type = re.search(r'\btype="([^"]+)"', attrs, re.I)
        itype = (m_type.group(1).lower() if m_type else "text")
        if itype in ("submit", "button", "image", "checkbox", "radio"):
            continue
        m_val = re.search(r'\bvalue="([^"]*)"', attrs, re.I)
        form_data[name] = html.unescape(m_val.group(1)) if m_val else ""

    def pick_select_option(select_name: str, target_int: int) -> str:
        m_sel = re.search(rf'<select[^>]+name="{re.escape(select_name)}"[^>]*>(.*?)</select>', home_html, re.S | re.I)
        if not m_sel:
            return str(target_int)
        vals = [html.unescape(v) for v in re.findall(r'<option[^>]*value="([^"]*)"', m_sel.group(1), re.I)]
        if str(target_int) in vals:
            return str(target_int)
        # Pick smallest numeric option >= target_int
        numeric = sorted(int(v) for v in vals if v.isdigit() and int(v) >= target_int)
        return str(numeric[0]) if numeric else ""

    for sel in re.finditer(r'<select\b([^>]+)>(.*?)</select>', home_html, re.S | re.I):
        m_name = re.search(r'\bname="([^"]+)"', sel.group(1), re.I)
        if not m_name:
            continue
        name = html.unescape(m_name.group(1))
        m_opt = re.search(r'<option[^>]*selected[^>]*value="([^"]*)"', sel.group(2), re.I)
        if not m_opt:
            m_opt = re.search(r'<option[^>]*value="([^"]*)"', sel.group(2), re.I)
        form_data[name] = html.unescape(m_opt.group(1)) if m_opt else ""

    # Apply our search criteria (Electric + 4WD + Year >= cut_y + Price <= 8.5M + Mileage <= 50k)
    form_data["__EVENTTARGET"] = ""
    form_data["__EVENTARGUMENT"] = ""
    form_data["ctl00$contentSearchEngine$ctl00$search_arf"] = year_from
    form_data["ctl00$contentSearchEngine$ctl00$search_vt"] = pick_select_option("ctl00$contentSearchEngine$ctl00$search_vt", price_to_k)
    form_data["ctl00$contentSearchEngine$ctl00$search_et"] = pick_select_option("ctl00$contentSearchEngine$ctl00$search_et", mileage_to_k)
    form_data["ctl00$contentSearchEngine$ctl00$search_drv_4"] = "on"
    form_data["ctl00$contentSearchEngine$ctl00$search_fe"] = "on"
    form_data["ctl00$contentSearchEngine$ctl00$btnSearch"] = "Leita"

    encoded = urllib.parse.urlencode(form_data).encode("utf-8")
    try:
        final_url, page1_html = open_url(
            post_url,
            data=encoded,
            extra_headers={
                "Content-Type": "application/x-www-form-urlencoded",
                "Referer": home_url,
                "Origin": "https://bilasolur.is",
            },
        )
    except Exception as e:
        return [], [f"bilasolur.is POST search: {e}"]

    m_guid = re.search(r"[?&]id=([0-9a-fA-F-]+)", final_url)
    search_guid = m_guid.group(1) if m_guid else ""

    pages_html: list[str] = [page1_html]
    seen_cids: set[str] = set()
    total_raw_cards = 0

    def parse_page_cards(pg_html: str) -> list[tuple[str, str]]:
        return re.findall(
            r'<a class="sr-link" href="(CarDetails\.aspx\?[^"]+)">(.*?)</a>',
            pg_html,
            re.S,
        )

    # Walk all result pages (48 cards/page) until a page has <48 cards or no new cars
    if search_guid and len(parse_page_cards(page1_html)) >= 40:
        for pg in range(2, 13):
            time.sleep(0.4)
            try:
                pg_url = f"https://bilasolur.is/SearchResults.aspx?page={pg}&id={search_guid}"
                _, pg_html = open_url(pg_url, extra_headers={"Referer": final_url})
                pg_cards = parse_page_cards(pg_html)
                if not pg_cards:
                    break
                pages_html.append(pg_html)
                if len(pg_cards) < 40:
                    break
            except Exception as e:
                errors.append(f"bilasolur.is page {pg}: {e}")
                break

    for pg_html in pages_html:
        cards = parse_page_cards(pg_html)
        total_raw_cards += len(cards)
        for raw_href, card_body in cards:
            href = html.unescape(raw_href)
            qs = urllib.parse.parse_qs(urllib.parse.urlparse(href).query)
            bid = (qs.get("bid") or [""])[0]
            cid = (qs.get("cid") or [""])[0]
            sid = (qs.get("sid") or [""])[0]
            if not cid or cid in seen_cids:
                continue
            seen_cids.add(cid)

            m_title = re.search(r'<div class="car-make-and-model">(.*?)</div>', card_body, re.S)
            if not m_title:
                continue
            raw_title = strip_tags(m_title.group(1))

            # Capture full tech-details block cleanly up to car-section
            m_tech = re.search(r'<div class="tech-details">(.*?)<div class="car-section">', card_body, re.S)
            tech_raw = m_tech.group(1) if m_tech else ""
            tech_all = strip_tags(tech_raw)

            if not re.search(r"\bRafmagn\b", tech_all, re.I):
                continue
            if re.search(r"Bensín|Dísil|Tengiltvinn|Hybrid|Plug", tech_all, re.I):
                continue
            if not re.search(r"Fjórhjóladrif", tech_all, re.I):
                continue

            m_first = re.search(r"<div[^>]*>(.*?)</div>", tech_raw, re.S)
            first_line = strip_tags(m_first.group(1)) if m_first else tech_all
            reg_month: int | None = None
            year = 0
            m_my = re.search(r"(\d{1,2})/(20\d{2})", first_line)
            if m_my:
                reg_month = int(m_my.group(1))
                year = int(m_my.group(2))
            else:
                m_y = re.search(r"\b(20\d{2})\b", first_line)
                if m_y:
                    year = int(m_y.group(1))

            if not passes_age_check(year, reg_month, cfg["max_age_months"]):
                continue

            is_new_vehicle = bool(re.search(r"Nýtt ökutæki", first_line, re.I))
            mileage_km: int | None = 0 if is_new_vehicle else None
            m_km = re.search(r"([\d.]+)\s*km", first_line, re.I)
            if m_km:
                mileage_km = int(m_km.group(1).replace(".", ""))
            if mileage_km is not None and mileage_km > max_km:
                continue

            m_pblk = re.search(r'<div class="car-price">(.*?)(?:<div class="pills">|$)', card_body, re.S)
            p_html = m_pblk.group(1) if m_pblk else ""
            active_p_html = re.sub(r'<div[^>]*line-through[^>]*>.*?</div>', '', p_html, flags=re.S | re.I)
            price_nums = [int(p.replace(".", "")) for p in re.findall(r"(\d{1,2}\.\d{3}\.\d{3})", strip_tags(active_p_html))]
            if not price_nums:
                continue
            price_isk = min(price_nums)

            tier = assign_tier(price_isk, cfg)
            if not tier:
                continue

            model_group = match_target_model(raw_title, cfg, exclusions, confirmed_awd=True)
            if not model_group:
                continue

            if is_new_vehicle and price_isk > cfg["primary_max_price_isk"]:
                continue

            img_url = ""
            m_img = re.search(r'<img class="swiper-slide"[^>]*src="([^"]+)"', card_body)
            if m_img:
                img_url = html.unescape(m_img.group(1))
            if not img_url:
                img_url = meta_by_model.get(model_group, {}).get("fallback_image", "")

            dealer = BILASOLUR_DEALERS.get(bid, f"Bílasölur (#{bid})" if bid else "Bílasölur.is")
            m_loc = re.search(r'class="pill pill-at-site"[^>]*title="([^"]+)"', card_body)
            if m_loc:
                loc_txt = re.sub(r"^Á staðnum\s*/\s*", "", html.unescape(m_loc.group(1))).strip()
                if loc_txt:
                    dealer = loc_txt if dealer.startswith("Bílasölur") else f"{dealer} ({loc_txt})"

            reg_str = f"Reg {reg_month:02d}/{year}" if reg_month else str(year)
            extra = "New stock" if is_new_vehicle else ""
            old_nums = [int(p.replace(".", "")) for p in re.findall(r"(\d{1,2}\.\d{3}\.\d{3})", strip_tags(p_html))]
            if old_nums and max(old_nums) > price_isk and "rafbílastyrk" not in strip_tags(p_html).lower():
                extra = f"{extra} · Was {fmt_isk_short(max(old_nums))}".strip(" ·")

            clean_url = f"https://bilasolur.is/CarDetails.aspx?bid={bid}&cid={cid}&sid={sid}" if sid else f"https://bilasolur.is/CarDetails.aspx?bid={bid}&cid={cid}"
            nice_title = f"{year} {raw_title.title()}" if str(year) not in raw_title else raw_title.title()

            results.append(
                Listing(
                    uid=f"bilasolur:{bid}:{cid}",
                    source="bilasolur.is",
                    category="used_demo",
                    model_group=model_group,
                    title=nice_title,
                    year=year,
                    reg_month=reg_month,
                    price_isk=price_isk,
                    mileage_km=mileage_km,
                    dealer=dealer,
                    url=clean_url,
                    listed_info=reg_str,
                    extra=extra,
                    tier=tier,
                    image_url=img_url,
                )
            )

    print(f"[SCAN] bilasolur.is debug: url={final_url[:75]} pages={len(pages_html)} raw_cards={total_raw_cards}", file=sys.stderr)
    return results, errors


# ---------------------------------------------------------------------------
# Source 1: allirbilar.is
# ---------------------------------------------------------------------------

def fetch_allirbilar(cfg: dict[str, Any], exclusions: list[re.Pattern[str]]) -> tuple[list[Listing], list[str]]:
    results: list[Listing] = []
    errors: list[str] = []
    cut_y, cut_m = rolling_cutoff(cfg["max_age_months"])
    year_min = cut_y if cut_m == 1 else cut_y + 1
    max_price = cfg["tentative_max_price_isk"]
    max_km = cfg["max_mileage_km"]
    meta_by_model = model_meta_map(cfg)

    base_qs = f"fuel=electric&drive=awd&yearMin={year_min}&priceMax={max_price}"
    page = 1
    total_pages = 1
    while page <= total_pages and page <= 10:
        url = f"https://allirbilar.is/en/search?{base_qs}&page={page}"
        try:
            page_html = http_get(url)
        except Exception as e:
            errors.append(f"allirbilar.is page {page}: {e}")
            break

        if page == 1:
            m_tot = re.search(r'\\"total\\":(\d+)', page_html)
            if m_tot:
                total_pages = max(1, (int(m_tot.group(1)) + 23) // 24)

        articles = re.findall(r"<article[^>]*>(.*?)</article>", page_html, re.S)
        if not articles:
            break

        for art in articles:
            m_link = re.search(
                r'data-testid="card-link"[^>]*href="(/en/car/(\d+)-[^"]+)"[^>]*>(.*?)</a>',
                art,
                re.S,
            )
            if not m_link:
                continue
            rel_href, car_id, raw_title = m_link.group(1), m_link.group(2), m_link.group(3)
            title = strip_tags(raw_title)

            m_yr = re.match(r"^(20\d{2})\s+", title) or re.search(r"-(20\d{2})$", rel_href)
            year = int(m_yr.group(1)) if m_yr else 0

            mileage_km: int | None = None
            m_usage = re.search(r'data-testid="card-usage"[^>]*>(.*?)</span>', art, re.S)
            if m_usage:
                m_km = re.search(r"([\d,.\s]+)\s*km", strip_tags(m_usage.group(1)), re.I)
                if m_km:
                    mileage_km = int(re.sub(r"[^\d]", "", m_km.group(1)))

            m_specs = re.search(r'data-testid="card-specs"[^>]*>(.*?)</p>', art, re.S)
            specs_txt = strip_tags(m_specs.group(1)) if m_specs else ""
            if re.search(r"hybrid|plug|petrol|diesel", specs_txt, re.I):
                continue

            price_isk = 0
            m_price = re.search(r'data-testid="card-price"[^>]*>(.*?)</p>', art, re.S)
            if m_price:
                digits = re.sub(r"[^\d]", "", strip_tags(m_price.group(1)))
                if digits:
                    price_isk = int(digits)

            dealer = "Iceland Dealer"
            listed_info = ""
            m_foot = re.search(r'<p class="mt-auto[^"]*"[^>]*>(.*?)</p>', art, re.S)
            if m_foot:
                spans = [strip_tags(s) for s in re.findall(r"<span[^>]*>(.*?)</span>", m_foot.group(1), re.S)]
                spans = [s for s in spans if s]
                if spans:
                    dealer = spans[0]
                if len(spans) > 1:
                    listed_info = spans[-1]

            if not passes_age_check(year, None, cfg["max_age_months"]):
                continue
            if mileage_km is not None and mileage_km > max_km:
                continue
            tier = assign_tier(price_isk, cfg)
            if not tier:
                continue

            model_group = match_target_model(title, cfg, exclusions, confirmed_awd=True)
            if not model_group:
                continue

            img_url = ""
            m_img = re.search(r'<img[^>]+src="([^"]+)"', art)
            if m_img:
                img_url = resolve_next_img_src(m_img.group(1), "https://allirbilar.is")
            if not img_url:
                img_url = meta_by_model.get(model_group, {}).get("fallback_image", "")

            if mileage_km is None and year >= date.today().year:
                listed_info = (f"{listed_info} · delivery stock").strip(" ·")

            results.append(
                Listing(
                    uid=f"allirbilar:{car_id}",
                    source="allirbilar.is",
                    category="used_demo",
                    model_group=model_group,
                    title=title,
                    year=year,
                    reg_month=None,
                    price_isk=price_isk,
                    mileage_km=mileage_km,
                    dealer=dealer,
                    url=f"https://allirbilar.is{rel_href}",
                    listed_info=listed_info,
                    tier=tier,
                    image_url=img_url,
                )
            )

        page += 1
        if page <= total_pages:
            time.sleep(1.5)

    return results, errors


# ---------------------------------------------------------------------------
# Source 2: notadir.is (Askja Notaðir JSON API)
# ---------------------------------------------------------------------------

def fetch_notadir(cfg: dict[str, Any], exclusions: list[re.Pattern[str]]) -> tuple[list[Listing], list[str]]:
    results: list[Listing] = []
    errors: list[str] = []
    max_km = cfg["max_mileage_km"]
    meta_by_model = model_meta_map(cfg)

    page = 1
    total_pages = 1
    while page <= total_pages and page <= 15:
        url = f"https://notadir.is/api/listings?fuel=2&page={page}"
        try:
            data = json.loads(http_get(url))
        except Exception as e:
            errors.append(f"notadir.is page {page}: {e}")
            break

        total_pages = int(data.get("meta", {}).get("pages", 1))
        vehicles = data.get("vehicles", [])
        if not vehicles:
            break

        for v in vehicles:
            if v.get("ELDSNEYTI") != 2 or v.get("DRIF") != 4:
                continue
            if v.get("ELDSNEYTI2", -1) not in (-1, 0, None):
                continue

            year = int(v.get("ARGERD") or v.get("EXT_ARGERD") or 0)
            reg_month_raw = v.get("SKRMANUDUR")
            reg_month = int(reg_month_raw) if isinstance(reg_month_raw, int) and 1 <= reg_month_raw <= 12 else None
            if not passes_age_check(year, reg_month, cfg["max_age_months"]):
                continue

            mileage_km = v.get("EXT_EKINNKM")
            if mileage_km is None and v.get("EKINN") is not None:
                mileage_km = int(v["EKINN"]) * 1000
            if mileage_km is not None and int(mileage_km) > max_km:
                continue

            verd = v.get("VERD") or 0
            price_isk = int(verd) * 1000 if int(verd) < 100000 else int(verd)
            tier = assign_tier(price_isk, cfg)
            if not tier:
                continue

            make = str(v.get("EXT_MODFRAMLEIDANDI") or "").strip()
            model = str(v.get("EXT_MODGERD") or "").strip()
            full_title = f"{year} {make.title()} {model}".strip()
            hp = v.get("HESTOFL")
            check_text = f"{full_title} {hp} hp" if hp else full_title

            model_group = match_target_model(check_text, cfg, exclusions, confirmed_awd=True)
            if not model_group:
                continue

            vid = v["ID"]
            gerd_id = v.get("EXT_MODGERDID", "")
            bid = v.get("EXT_BILASALAID", "")
            listing_url = f"https://notadir.is/soluskra/{vid}?gerd={gerd_id}&bid={bid}"
            dealer = re.sub(r"\s+", " ", str(v.get("STADSETNING") or "Askja Notaðir")).strip()
            skrdags = str(v.get("SKRDAGS") or "")[:10]
            reg_str = f"Reg {reg_month:02d}/{year}" if reg_month else str(year)
            extra = f"{hp} hp" if hp else ""

            img_url = ""
            photos = v.get("photos") or []
            if photos and bid:
                img_url = f"https://bilasolur.is/CarImage.aspx?s={bid}&c={vid}&p={photos[0]['id']}&w=600"
            if not img_url:
                img_url = meta_by_model.get(model_group, {}).get("fallback_image", "")

            results.append(
                Listing(
                    uid=f"notadir:{vid}",
                    source="notadir.is",
                    category="used_demo",
                    model_group=model_group,
                    title=full_title,
                    year=year,
                    reg_month=reg_month,
                    price_isk=price_isk,
                    mileage_km=int(mileage_km) if mileage_km is not None else None,
                    dealer=dealer,
                    url=listing_url,
                    listed_info=f"{reg_str} · Updated {skrdags}" if skrdags else reg_str,
                    extra=extra,
                    tier=tier,
                    image_url=img_url,
                )
            )

        page += 1
        if page <= total_pages:
            time.sleep(0.4)

    return results, errors


# ---------------------------------------------------------------------------
# Source 3: auto.is
# ---------------------------------------------------------------------------

def fetch_auto_is(cfg: dict[str, Any], exclusions: list[re.Pattern[str]]) -> tuple[list[Listing], list[str]]:
    results: list[Listing] = []
    errors: list[str] = []
    cut_y, cut_m = rolling_cutoff(cfg["max_age_months"])
    year_min = cut_y if cut_m == 1 else cut_y + 1
    max_price = cfg["tentative_max_price_isk"]
    max_km = cfg["max_mileage_km"]
    meta_by_model = model_meta_map(cfg)

    seen_urls: set[str] = set()
    for page in range(1, 4):
        url = (
            f"https://auto.is/en/cars?yearFrom={year_min}"
            f"&priceTo={max_price}&mileageTo={max_km}&page={page}"
        )
        try:
            page_html = http_get(url)
        except Exception as e:
            errors.append(f"auto.is page {page}: {e}")
            break

        ld_blocks = re.findall(
            r'<script[^>]*type="application/ld\+json"[^>]*>(.*?)</script>',
            page_html,
            re.S,
        )
        items: list[dict[str, Any]] = []
        for blk in ld_blocks:
            try:
                parsed = json.loads(blk)
                if parsed.get("@type") == "ItemList":
                    items = parsed.get("itemListElement", [])
                    break
            except Exception:
                continue

        if not items:
            break

        new_on_page = 0
        for entry in items:
            car = entry.get("item", {})
            car_url = str(car.get("url") or "")
            if not car_url or car_url in seen_urls:
                continue
            seen_urls.add(car_url)
            new_on_page += 1

            name = str(car.get("name") or "").strip()
            year = int(car.get("vehicleModelDate") or 0)
            mileage_val = (car.get("mileageFromOdometer") or {}).get("value")
            mileage_km = int(mileage_val) if mileage_val is not None else None
            price_val = (car.get("offers") or {}).get("price")
            price_isk = int(price_val) if price_val is not None else 0
            img_url = str(car.get("image") or "").strip()

            if not passes_age_check(year, None, cfg["max_age_months"]):
                continue
            if mileage_km is not None and mileage_km > max_km:
                continue
            tier = assign_tier(price_isk, cfg)
            if not tier:
                continue

            candidate_target = None
            for target in cfg["target_models"]:
                if any(re.search(p, name, re.I) for p in target["make_patterns"]) and any(
                    re.search(p, name, re.I) for p in target["model_patterns"]
                ):
                    candidate_target = target["name"]
                    break
            if not candidate_target:
                continue

            time.sleep(0.5)
            try:
                detail_html = http_get(car_url)
            except Exception as e:
                errors.append(f"auto.is detail {car_url}: {e}")
                continue

            detail_text = strip_tags(detail_html)
            m_h1 = re.search(r"<h1[^>]*>(.*?)</h1>", detail_html, re.S)
            full_title = strip_tags(m_h1.group(1)) if m_h1 else f"{year} {name}"

            is_electric = bool(re.search(r"\b(?:electric|rafmagn)\b", detail_text, re.I)) and not bool(
                re.search(r"\b(?:plug-?in\s*hybrid|hybrid|tengiltvinn|petrol|diesel)\b", full_title, re.I)
            )
            is_awd = bool(
                re.search(r'"drivetrain"\s*:\s*"(?:awd|4wd)"', detail_html, re.I)
                or re.search(r"\b(?:all-wheel drive|four-wheel drive|fjórhjóladrif|awd|4motion|e-4orce|85x|80x)\b", detail_text, re.I)
            )
            is_2wd_explicit = bool(
                re.search(r'"drivetrain"\s*:\s*"(?:fwd|rwd)"', detail_html, re.I)
                or re.search(r"\b(?:front-wheel drive|rear-wheel drive|framhjóladrif|afturhjóladrif)\b", detail_text, re.I)
            )
            is_phev_explicit = bool(
                re.search(r'"fuelType"\s*:\s*"(?:hybrid|plugin_hybrid|petrol|diesel)"', detail_html, re.I)
            )

            if not is_electric or not is_awd or is_2wd_explicit or is_phev_explicit:
                continue

            model_group = match_target_model(full_title, cfg, exclusions, confirmed_awd=True)
            if not model_group:
                continue

            if not img_url:
                img_url = meta_by_model.get(model_group, {}).get("fallback_image", "")

            car_slug_id = car_url.rstrip("/").split("/")[-1]
            results.append(
                Listing(
                    uid=f"autois:{car_slug_id}",
                    source="auto.is",
                    category="used_demo",
                    model_group=model_group,
                    title=full_title if str(year) in full_title else f"{year} {full_title}",
                    year=year,
                    reg_month=None,
                    price_isk=price_isk,
                    mileage_km=mileage_km,
                    dealer="Auto.is (Private/Dealer)",
                    url=car_url,
                    tier=tier,
                    image_url=img_url,
                )
            )

        if new_on_page == 0 or len(items) < 12:
            break
        time.sleep(0.5)

    return results, errors


# ---------------------------------------------------------------------------
# Source 4: veldurafbil.is
# ---------------------------------------------------------------------------

def fetch_veldurafbil(cfg: dict[str, Any], exclusions: list[re.Pattern[str]]) -> tuple[list[Listing], list[str]]:
    if not cfg.get("include_new_offers", True):
        return [], []

    results: list[Listing] = []
    try:
        page_html = http_get("https://veldurafbil.is/")
    except Exception as e:
        return [], [f"veldurafbil.is: {e}"]

    articles = re.findall(r'<article id="car-([^"]+)"[^>]*>(.*?)</article>', page_html, re.S)
    cur_year = date.today().year

    for slug, body in articles:
        text = strip_tags(body)

        if not re.search(r"\bAWD\b|Fjórhjóladrif", text, re.I):
            continue
        if re.search(r"\b(?:RWD|FWD)\b|Afturhjóladrif|Framhjóladrif", text, re.I):
            continue

        m_h2 = re.search(r"<h2[^>]*>(.*?)</h2>", body, re.S)
        title = strip_tags(m_h2.group(1)) if m_h2 else slug.replace("-", " ").title()

        m_price = re.search(r"(\d{1,2}\.\d{3}\.\d{3})\s*kr\.", text)
        if not m_price:
            continue
        price_isk = int(m_price.group(1).replace(".", ""))
        tier = assign_tier(price_isk, cfg)
        if not tier:
            continue

        model_group = match_target_model(title, cfg, exclusions, confirmed_awd=True)
        if not model_group:
            continue

        extras: list[str] = []
        if "með styrk" in text.lower():
            extras.append("w/ EV grant")
        m_bat = re.search(r"Rafhlaða\s*([\d,]+)\s*kWh", text)
        if m_bat:
            extras.append(f"{m_bat.group(1)} kWh")
        m_rng = re.search(r"Drægni\s*(\d+)\s*km", text)
        if m_rng:
            extras.append(f"{m_rng.group(1)} km WLTP")

        m_dealer = re.search(r'<a[^>]+href="(https?://[^"]+)"[^>]*target="_blank"', body)
        detail_url = f"https://veldurafbil.is/bill/{slug}"
        dealer_host = ""
        if m_dealer:
            dealer_host = urllib.parse.urlparse(m_dealer.group(1)).netloc.replace("www.", "")

        img_url = f"https://veldurafbil.is/images/{slug}.jpg"
        m_img = re.search(r'<img[^>]+src="([^"]+)"', body)
        if m_img:
            resolved = resolve_next_img_src(m_img.group(1), "https://veldurafbil.is")
            if resolved:
                img_url = resolved

        results.append(
            Listing(
                uid=f"veldurafbil:{slug}",
                source="veldurafbil.is",
                category="new_offer",
                model_group=model_group,
                title=f"{cur_year} {title} (New)",
                year=cur_year,
                reg_month=None,
                price_isk=price_isk,
                mileage_km=0,
                dealer=dealer_host or "Icelandic Dealer (New)",
                url=detail_url,
                extra=" · ".join(extras),
                tier=tier,
                image_url=img_url,
            )
        )

    return results, []


# ---------------------------------------------------------------------------
# Deduplication, State & Diff Engine
# ---------------------------------------------------------------------------

def deduplicate(listings: list[Listing]) -> list[Listing]:
    priority = {"notadir.is": 0, "bilasolur.is": 1, "allirbilar.is": 2, "auto.is": 3, "veldurafbil.is": 4}
    trusted = [x for x in listings if is_trusted_listing_url(x.url)]
    sorted_items = sorted(trusted, key=lambda x: (priority.get(x.source, 9), x.price_isk))

    kept: list[Listing] = []
    fingerprints: dict[tuple[Any, ...], Listing] = {}
    stock_counts: dict[tuple[Any, ...], int] = {}
    for item in sorted_items:
        if item.category == "new_offer":
            kept.append(item)
            continue
        km_bucket = round(item.mileage_km / 1000) if item.mileage_km is not None else None
        fp = (item.model_group, item.year, item.price_isk, km_bucket)
        if fp in fingerprints:
            existing = fingerprints[fp]
            if existing.source != item.source:
                if not existing.image_url and item.image_url:
                    existing.image_url = item.image_url
                if item.source not in existing.extra:
                    existing.extra = f"{existing.extra} · also on {item.source}".strip(" ·")
                continue
            # Collapse identical 0 km dealer stock units (e.g. 6 color variants at the same dealer)
            if item.mileage_km == 0 and existing.dealer == item.dealer:
                stock_counts[fp] = stock_counts.get(fp, 1) + 1
                cnt = stock_counts[fp]
                existing.extra = re.sub(r"\s*·?\s*\d+ units in stock", "", existing.extra).strip(" ·")
                existing.extra = f"{existing.extra} · {cnt} units in stock".strip(" ·")
                continue
        fingerprints[fp] = item
        kept.append(item)
    return kept


def load_state() -> dict[str, Any]:
    if not STATE_PATH.exists():
        return {"last_run": None, "listings": {}, "history": {}}
    data = json.loads(STATE_PATH.read_text(encoding="utf-8"))
    data.setdefault("history", {})
    return data


def save_state(listings: list[Listing], history: dict[str, dict[str, Any]], now_iso: str) -> None:
    DATA_DIR.mkdir(parents=True, exist_ok=True)
    payload = {
        "last_run": now_iso,
        "listings": {item.uid: asdict(item) for item in listings},
        "history": history,
    }
    STATE_PATH.write_text(json.dumps(payload, indent=2, ensure_ascii=False), encoding="utf-8")


def compute_diff(prev_state: dict[str, Any], current: list[Listing]) -> dict[str, Any]:
    prev_map: dict[str, dict[str, Any]] = prev_state.get("listings", {})
    curr_map: dict[str, Listing] = {item.uid: item for item in current}
    is_first_run = prev_state.get("last_run") is None

    new_items: list[Listing] = []
    price_changes: list[dict[str, Any]] = []
    removed_items: list[dict[str, Any]] = []

    if not is_first_run:
        for uid, item in curr_map.items():
            if uid not in prev_map:
                new_items.append(item)
            else:
                old = prev_map[uid]
                old_price = int(old.get("price_isk", 0))
                if old_price != item.price_isk:
                    price_changes.append(
                        {
                            "item": item,
                            "old_price": old_price,
                            "new_price": item.price_isk,
                            "delta": item.price_isk - old_price,
                        }
                    )

        for uid, old in prev_map.items():
            if uid not in curr_map:
                removed_items.append(old)

    return {
        "is_first_run": is_first_run,
        "last_run": prev_state.get("last_run"),
        "new_items": sorted(new_items, key=lambda x: (x.category, x.price_isk)),
        "price_changes": sorted(price_changes, key=lambda x: x["delta"]),
        "removed_items": removed_items,
    }


# ---------------------------------------------------------------------------
# Interactive Mobile Web App (docs/index.html) for GitHub Pages
# ---------------------------------------------------------------------------

def _build_webapp_payload(
    listings: list[Listing],
    diff: dict[str, Any],
    history: dict[str, dict[str, Any]],
    benchmarks: dict[str, int],
    thumb_map: dict[str, str],
    cfg: dict[str, Any],
    run_date: str,
    run_time_utc: str,
) -> dict[str, Any]:
    meta_by_model = model_meta_map(cfg)
    primary_cap = cfg["primary_max_price_isk"]
    tentative_cap = cfg["tentative_max_price_isk"]
    cut_y, cut_m = rolling_cutoff(cfg["max_age_months"])
    loan_defaults = cfg.get("loan_defaults") or {
        "bank_label": "Arion Grænt bílalán",
        "down_payment_pct": 20,
        "term_years": 7,
        "ev_discount_pct": 0.6,
        "arion_tiers": [
            {"min_down_pct": 50, "ltv_label": "0–50% LTV", "std_rate": 9.85, "ev_rate": 9.25},
            {"min_down_pct": 40, "ltv_label": "51–60% LTV", "std_rate": 10.60, "ev_rate": 10.00},
            {"min_down_pct": 30, "ltv_label": "61–70% LTV", "std_rate": 10.65, "ev_rate": 10.05},
            {"min_down_pct": 20, "ltv_label": "71–80% LTV", "std_rate": 10.85, "ev_rate": 10.25},
        ],
    }

    used_all = sort_by_priority([x for x in listings if x.category == "used_demo"], cfg)
    new_all = sort_by_priority([x for x in listings if x.category == "new_offer"], cfg)

    used_p_cnt = sum(1 for x in used_all if x.tier == "primary")
    used_t_cnt = sum(1 for x in used_all if x.tier == "tentative")

    def pack_item(it: Listing) -> dict[str, Any]:
        meta = meta_by_model.get(it.model_group, {})
        prio = model_priority(it.model_group, cfg)
        sav = compute_savings(it, benchmarks, cfg)
        hm = listing_history_metrics(it.uid, it.price_isk, history, run_date)
        cp_val = meta.get("carplay", "")
        if meta.get("carplay_new_order") and (it.category == "new_offer" or it.year >= 2027):
            cp_val = meta["carplay_new_order"]
        hud_val = meta.get("hud", "")
        hud_trims = meta.get("hud_trims") or []
        if hud_trims and meta.get("hud_when_trim"):
            title_l = it.title.lower()
            if any(re.search(rf"\b{re.escape(tk.lower())}\b", title_l) for tk in hud_trims):
                hud_val = meta["hud_when_trim"]
        return {
            "uid": it.uid,
            "category": it.category,
            "tier": it.tier,
            "model": it.model_group,
            "title": it.title,
            "year": it.year,
            "price": it.price_isk,
            "priceShort": fmt_isk_short(it.price_isk),
            "priceFull": fmt_isk(it.price_isk),
            "newPrice": sav["new_price"],
            "newPriceShort": fmt_isk_short(sav["new_price"]) if sav["new_price"] else "",
            "savedIsk": sav["saved_isk"],
            "savedPct": sav["saved_pct"],
            "savedLabel": sav["label"],
            "daysOnMarket": hm["days_on_market"],
            "firstSeen": hm["first_seen"],
            "priceDropIsk": hm["price_drop_isk"],
            "priceHistory": hm["price_history"],
            "km": it.mileage_km if it.mileage_km is not None else -1,
            "kmShort": fmt_km_short(it.mileage_km),
            "dealer": it.dealer,
            "url": it.url,
            "source": it.source,
            "listedInfo": it.listed_info,
            "extra": it.extra,
            "image": thumb_map.get(it.uid) or it.image_url or meta.get("fallback_image", ""),
            "fallbackImage": it.image_url or meta.get("fallback_image", ""),
            "priority": prio,
            "priorityLabel": meta.get("priority_label") or "UNTESTED",
            "clearance": meta.get("clearance", ""),
            "boot": meta.get("boot", ""),
            "audio": meta.get("audio", ""),
            "carplay": cp_val,
            "hud": hud_val,
        }

    payload = {
        "runDate": run_date,
        "runTimeUtc": run_time_utc,
        "primaryCap": primary_cap,
        "tentativeCap": tentative_cap,
        "maxKm": cfg["max_mileage_km"],
        "maxAgeMo": cfg["max_age_months"],
        "cutoff": f"{cut_y}-{cut_m:02d}+",
        "loanDefaults": loan_defaults,
        "counts": {
            "usedPrimary": used_p_cnt,
            "usedTentative": used_t_cnt,
            "newOffers": len(new_all),
            "newToday": len(diff["new_items"]),
            "priceDrops": sum(1 for c in diff["price_changes"] if c["delta"] < 0),
            "removed": len(diff["removed_items"]),
        },
        "diff": {
            "isFirstRun": diff["is_first_run"],
            "newItems": [pack_item(x) for x in sort_by_priority(diff["new_items"], cfg)],
            "priceChanges": [
                {
                    "item": pack_item(c["item"]),
                    "oldPrice": fmt_isk_short(c["old_price"]),
                    "newPrice": fmt_isk_short(c["new_price"]),
                    "delta": c["delta"],
                }
                for c in diff["price_changes"]
            ],
            "removedItems": [
                {
                    "title": o.get("title", ""),
                    "price": fmt_isk_short(int(o.get("price_isk", 0))),
                    "dealer": o.get("dealer", ""),
                }
                for o in diff["removed_items"]
            ],
        },
        "items": [pack_item(x) for x in used_all + new_all],
    }
    return payload


def build_interactive_webapp(
    listings: list[Listing],
    diff: dict[str, Any],
    history: dict[str, dict[str, Any]],
    benchmarks: dict[str, int],
    thumb_map: dict[str, str],
    cfg: dict[str, Any],
    run_date: str,
    run_time_utc: str,
) -> str:
    payload = _build_webapp_payload(listings, diff, history, benchmarks, thumb_map, cfg, run_date, run_time_utc)
    data_json = json.dumps(payload, ensure_ascii=False).replace("</", "<\\/")

    return f"""<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8" />
<meta name="viewport" content="width=device-width, initial-scale=1, viewport-fit=cover" />
<meta name="theme-color" content="#0b1120" />
<meta name="apple-mobile-web-app-capable" content="yes" />
<meta name="apple-mobile-web-app-status-bar-style" content="black-translucent" />
<meta name="apple-mobile-web-app-title" content="EV Watch" />
<title>Iceland AWD EV Watch</title>
<style>
  * {{ box-sizing: border-box; margin: 0; padding: 0; -webkit-tap-highlight-color: transparent; }}
  :root {{
    --bg: #0b1120;
    --card: rgba(30, 41, 59, 0.78);
    --border: rgba(148, 163, 184, 0.16);
    --text: #f8fafc;
    --muted: #94a3b8;
    --emerald: #34d399;
    --amber: #fbbf24;
    --cyan: #38bdf8;
    --rose: #fb7185;
  }}
  html, body {{ overflow-x: hidden; max-width: 100%; }}
  body {{
    font-family: -apple-system, BlinkMacSystemFont, 'Segoe UI', Roboto, sans-serif;
    background: linear-gradient(165deg, #0b1120 0%, #111827 55%, #0f172a 100%);
    color: var(--text);
    min-height: 100vh;
    padding: max(16px, env(safe-area-inset-top)) 14px max(32px, env(safe-area-inset-bottom));
  }}
  .wrap {{ max-width: 780px; width: 100%; margin: 0 auto; }}
  a {{ color: inherit; text-decoration: none; }}

  .header {{ display: flex; flex-wrap: wrap; justify-content: space-between; align-items: flex-start; gap: 8px; margin-bottom: 10px; }}
  .brand {{ font-size: 11px; font-weight: 800; letter-spacing: 1.5px; color: var(--cyan); text-transform: uppercase; }}
  h1 {{ font-size: 22px; font-weight: 800; letter-spacing: -0.4px; margin-top: 2px; }}
  .header-right {{ display: flex; align-items: center; gap: 6px; }}
  .cmp-link {{
    background: rgba(52, 211, 153, 0.14); border: 1px solid rgba(52, 211, 153, 0.4);
    color: #6ee7b7; font-size: 12px; font-weight: 700; padding: 5px 11px; border-radius: 999px; white-space: nowrap;
  }}
  .date-pill {{
    background: rgba(56, 189, 248, 0.14); border: 1px solid rgba(56, 189, 248, 0.35);
    color: #7dd3fc; font-size: 12px; font-weight: 700; padding: 5px 11px; border-radius: 999px; white-space: nowrap;
  }}
  .sub {{ font-size: 12px; color: var(--muted); margin-bottom: 14px; line-height: 1.4; }}

  .kpis {{ display: grid; grid-template-columns: repeat(4, 1fr); gap: 8px; margin-bottom: 12px; }}
  .kpi {{ background: var(--card); border: 1px solid var(--border); border-radius: 12px; padding: 10px; }}
  .kpi.glow {{ border-color: rgba(16, 185, 129, 0.55); background: rgba(6, 78, 59, 0.35); }}
  .kpi-num {{ font-size: 22px; font-weight: 800; line-height: 1.1; }}
  .kpi-num.emerald {{ color: var(--emerald); }}
  .kpi-num.amber {{ color: var(--amber); }}
  .kpi-num.cyan {{ color: var(--cyan); }}
  .kpi-num.rose {{ color: var(--rose); }}
  .kpi-lbl {{ font-size: 10px; font-weight: 700; color: var(--muted); margin-top: 3px; text-transform: uppercase; letter-spacing: 0.3px; }}

  .loan-panel {{
    background: var(--card); border: 1px solid var(--border); border-radius: 14px;
    margin-bottom: 12px; overflow: hidden;
  }}
  .loan-toggle {{
    width: 100%; background: none; border: none; color: var(--text); cursor: pointer;
    padding: 11px 14px; display: flex; justify-content: space-between; align-items: center;
    font-size: 12.5px; font-weight: 700;
  }}
  .loan-toggle span.muted {{ color: var(--muted); font-weight: 600; font-size: 11.5px; }}
  .loan-body {{ display: none; padding: 0 14px 14px; border-top: 1px solid rgba(148,163,184,0.12); }}
  .loan-body.open {{ display: block; }}
  .loan-grid {{ display: grid; grid-template-columns: 1.3fr 1fr; gap: 12px; margin-top: 10px; }}
  .loan-field label {{ display: flex; justify-content: space-between; font-size: 11px; color: var(--muted); font-weight: 600; margin-bottom: 5px; }}
  .loan-field strong {{ color: var(--cyan); }}
  .loan-field input[type="range"] {{ width: 100%; accent-color: #38bdf8; cursor: pointer; }}
  .dp-presets, .term-btns {{ display: flex; gap: 5px; margin-top: 6px; }}
  .term-btn, .dp-btn {{
    flex: 1; background: rgba(15,23,42,0.75); color: #cbd5e1; border: 1px solid var(--border);
    border-radius: 8px; padding: 5px 0; font-size: 11px; font-weight: 700; cursor: pointer;
  }}
  .term-btn.active, .dp-btn.active {{ background: #0284c7; border-color: #38bdf8; color: #fff; }}
  .tier-strip {{ display: grid; grid-template-columns: repeat(4, 1fr); gap: 6px; margin-top: 10px; }}
  .tier-box {{
    background: rgba(15, 23, 42, 0.65); border: 1px solid var(--border); border-radius: 9px;
    padding: 6px 8px; text-align: center; cursor: pointer;
  }}
  .tier-box.active {{ border-color: rgba(52, 211, 153, 0.7); background: rgba(6, 78, 59, 0.42); }}
  .tier-pct {{ font-size: 10.5px; font-weight: 800; color: var(--muted); }}
  .tier-box.active .tier-pct {{ color: var(--emerald); }}
  .tier-rate {{ font-size: 13px; font-weight: 800; color: #f8fafc; margin-top: 1px; }}
  .tier-std {{ font-size: 9.5px; color: #64748b; }}
  @media (max-width: 560px) {{ .tier-strip {{ grid-template-columns: repeat(2, 1fr); }} }}

  .diff-box {{
    background: var(--card); border: 1px solid var(--border);
    border-radius: 14px; padding: 12px 14px; margin-bottom: 14px; font-size: 13px;
  }}
  .diff-box.hot {{ border-color: rgba(52, 211, 153, 0.45); }}
  .diff-title {{ font-size: 11px; font-weight: 800; letter-spacing: 0.9px; text-transform: uppercase; color: var(--muted); margin-bottom: 7px; }}
  .diff-row {{ display: flex; align-items: center; gap: 8px; padding: 6px 0; border-top: 1px solid rgba(148,163,184,0.1); }}
  .diff-row:first-of-type {{ border-top: none; padding-top: 0; }}
  .diff-link {{ flex: 1; font-weight: 600; color: #f1f5f9; }}
  .diff-price {{ font-weight: 800; white-space: nowrap; }}
  .tag {{ font-size: 10px; font-weight: 800; padding: 2px 7px; border-radius: 5px; }}
  .tag.emerald {{ background: #059669; color: #ecfdf5; }}
  .tag.amber {{ background: #d97706; color: #fffbeb; }}
  .tag.rose {{ background: #e11d48; color: #fff1f2; }}

  .controls {{
    display: flex; flex-wrap: wrap; justify-content: space-between; align-items: center;
    gap: 8px; margin-bottom: 12px; position: sticky; top: 0; z-index: 20;
    background: rgba(11, 17, 32, 0.9); backdrop-filter: blur(10px); padding: 8px 0;
  }}
  .tabs {{ display: flex; gap: 6px; overflow-x: auto; padding-bottom: 2px; }}
  .tab {{
    background: rgba(30, 41, 59, 0.85); color: #cbd5e1; border: 1px solid var(--border);
    border-radius: 999px; padding: 6px 12px; font-size: 12px; font-weight: 700; cursor: pointer; white-space: nowrap;
  }}
  .tab.active {{ background: #0284c7; border-color: #38bdf8; color: #fff; }}
  .sort-sel {{
    background: rgba(30, 41, 59, 0.95); color: #e2e8f0; border: 1px solid var(--border);
    border-radius: 999px; padding: 6px 12px; font-size: 12px; font-weight: 600; cursor: pointer;
  }}

  .sec-hdr {{
    font-size: 11px; font-weight: 800; letter-spacing: 0.8px; text-transform: uppercase;
    color: var(--muted); margin: 16px 0 10px; display: flex; flex-wrap: wrap; justify-content: space-between; gap: 4px;
  }}
  .list {{ display: flex; flex-direction: column; gap: 11px; }}
  .car-card {{
    position: relative; display: flex; gap: 12px; padding: 11px;
    background: var(--card); border: 1px solid var(--border);
    border-radius: 15px; transition: transform 0.12s ease, border-color 0.15s ease;
  }}
  .car-card:hover {{ border-color: rgba(56, 189, 248, 0.55); }}
  .car-card.primary {{
    border-color: rgba(52, 211, 153, 0.55);
    background: linear-gradient(135deg, rgba(6, 78, 59, 0.42), rgba(30, 41, 59, 0.85));
  }}
  .car-card.starred {{ box-shadow: 0 0 0 1px rgba(250, 204, 21, 0.55); }}

  .thumb {{
    position: relative; width: 156px; height: 118px; flex-shrink: 0;
    border-radius: 10px; overflow: hidden; background: #1e293b;
  }}
  .thumb img {{ width: 100%; height: 100%; object-fit: cover; display: block; }}
  .pill {{ position: absolute; font-size: 9px; font-weight: 800; padding: 2px 6px; border-radius: 5px; letter-spacing: 0.4px; }}
  .pill.top {{ top: 6px; left: 6px; }}
  .pill.bot {{ bottom: 6px; left: 6px; }}
  .pill.primary {{ background: #10b981; color: #022c22; }}
  .pill.tentative {{ background: rgba(15, 23, 42, 0.85); color: var(--amber); border: 1px solid rgba(251, 191, 36, 0.45); }}
  .pill.new-offer {{ background: rgba(14, 165, 233, 0.92); color: #082f49; }}
  .pill.p1 {{ background: #f59e0b; color: #1c1917; }}
  .pill.p2 {{ background: #38bdf8; color: #082f49; }}
  .pill.p3 {{ background: #a78bfa; color: #1e1b4b; }}
  .pill.p-other {{ background: rgba(15, 23, 42, 0.8); color: #94a3b8; border: 1px solid rgba(148, 163, 184, 0.3); }}

  .card-actions {{
    position: absolute; top: 6px; right: 6px; display: flex; gap: 5px; z-index: 5;
  }}
  .act-btn {{
    width: 28px; height: 28px; border-radius: 8px; border: 1px solid rgba(148,163,184,0.28);
    background: rgba(15, 23, 42, 0.82); color: #cbd5e1; font-size: 13px;
    display: flex; align-items: center; justify-content: center; cursor: pointer;
  }}
  .act-btn.starred {{ background: rgba(245, 158, 11, 0.25); border-color: #fbbf24; color: #fbbf24; }}
  .act-btn:hover {{ border-color: #38bdf8; }}

  .body {{ flex: 1; min-width: 0; display: flex; flex-direction: column; justify-content: space-between; }}
  .top-row {{ display: flex; justify-content: space-between; align-items: flex-start; gap: 8px; }}
  .title {{ font-size: 14.5px; font-weight: 700; line-height: 1.25; }}
  .price-col {{ text-align: right; flex-shrink: 0; }}
  .price {{ font-size: 15.5px; font-weight: 800; white-space: nowrap; }}
  .price.primary {{ color: var(--emerald); }}
  .price.tentative {{ color: var(--amber); }}
  .price.new-offer {{ color: var(--cyan); }}
  .monthly {{ font-size: 11px; font-weight: 700; color: #cbd5e1; margin-top: 2px; white-space: nowrap; }}
  .down-sub {{ font-size: 10px; font-weight: 600; color: #64748b; white-space: nowrap; }}
  .meta {{ font-size: 12px; color: var(--muted); margin-top: 3px; line-height: 1.35; }}

  .deal-badges {{ display: flex; flex-wrap: wrap; gap: 5px; margin-top: 6px; }}
  .deal-pill {{ font-size: 10.5px; font-weight: 700; padding: 2px 7px; border-radius: 6px; }}
  .deal-pill.good {{ background: rgba(16, 185, 129, 0.18); color: #34d399; border: 1px solid rgba(52, 211, 153, 0.35); }}
  .deal-pill.mid {{ background: rgba(56, 189, 248, 0.14); color: #7dd3fc; border: 1px solid rgba(56, 189, 248, 0.3); }}
  .deal-pill.warn {{ background: rgba(244, 63, 94, 0.16); color: #fda4af; border: 1px solid rgba(251, 113, 133, 0.35); }}
  .deal-pill.dom {{ background: rgba(245, 158, 11, 0.14); color: #fcd34d; border: 1px solid rgba(251, 191, 36, 0.3); }}
  .deal-pill.drop {{ background: rgba(16, 185, 129, 0.25); color: #6ee7b7; border: 1px solid rgba(52, 211, 153, 0.5); }}

  .bar-wrap {{ margin: 7px 0 5px; }}
  .bar-track {{ position: relative; height: 6px; background: rgba(15, 23, 42, 0.85); border-radius: 999px; }}
  .bar-fill {{ height: 100%; border-radius: 999px; }}
  .bar-fill.primary {{ background: linear-gradient(90deg, #10b981, #34d399); }}
  .bar-fill.tentative {{ background: linear-gradient(90deg, #38bdf8, #fbbf24); }}
  .bar-marker {{ position: absolute; top: -2px; width: 2px; height: 10px; background: var(--emerald); border-radius: 2px; }}
  .bar-labels {{ position: relative; display: flex; justify-content: space-between; font-size: 9.5px; color: #64748b; margin-top: 2px; }}
  .bar-target {{ position: absolute; transform: translateX(-50%); color: var(--emerald); font-weight: 700; }}

  .specs {{ display: flex; flex-wrap: wrap; gap: 5px; margin-top: 3px; }}
  .spec {{
    font-size: 10.5px; font-weight: 600; color: #cbd5e1;
    background: rgba(15, 23, 42, 0.65); border: 1px solid rgba(148, 163, 184, 0.18);
    padding: 2px 7px; border-radius: 6px;
  }}
  .spec.warn {{ color: #fff1f2; border-color: #f43f5e; background: #be123c; font-weight: 800; }}
  .spec.plus {{ color: #6ee7b7; border-color: rgba(52, 211, 153, 0.35); background: rgba(16, 185, 129, 0.12); }}
  .cta {{ font-size: 11px; font-weight: 700; color: var(--cyan); margin-top: 5px; }}
  .empty {{ padding: 24px; text-align: center; color: var(--muted); background: var(--card); border-radius: 14px; font-size: 13.5px; }}

  .dealers {{
    margin-top: 20px; padding: 12px 14px; background: rgba(30, 41, 59, 0.55);
    border: 1px solid var(--border); border-radius: 14px;
  }}
  .dealers-title {{ font-size: 10.5px; font-weight: 800; letter-spacing: 0.9px; text-transform: uppercase; color: var(--muted); margin-bottom: 8px; }}
  .dealer-links {{ display: flex; flex-wrap: wrap; gap: 7px; }}
  .dealer-chip {{
    font-size: 12px; font-weight: 700; color: #e2e8f0;
    background: rgba(15, 23, 42, 0.78); border: 1px solid rgba(148, 163, 184, 0.22);
    padding: 6px 11px; border-radius: 999px;
  }}
  .dealer-chip:hover {{ border-color: var(--cyan); color: var(--cyan); }}

  .hidden-bar {{
    margin-top: 14px; display: flex; justify-content: center;
  }}
  .hidden-btn {{
    background: none; border: 1px solid var(--border); color: var(--muted);
    border-radius: 999px; padding: 6px 14px; font-size: 12px; font-weight: 600; cursor: pointer;
  }}
  .footer {{ margin-top: 16px; font-size: 11px; color: #64748b; display: flex; flex-wrap: wrap; justify-content: space-between; gap: 6px; }}

  @media (max-width: 560px) {{
    .car-card {{ flex-direction: column; gap: 10px; }}
    .thumb {{ width: 100%; height: 190px; }}
    .kpis {{ grid-template-columns: repeat(2, 1fr); }}
    .loan-grid {{ grid-template-columns: 1fr; }}
    .title {{ font-size: 14px; }}
    .price {{ font-size: 14.5px; }}
  }}
</style>
</head>
<body>
<div class="wrap">
  <div class="header">
    <div>
      <div class="brand">Iceland EV Market Radar</div>
      <h1>AWD Electric SUV Watch</h1>
    </div>
    <div class="header-right">
      <a class="cmp-link" href="sheet.html">A4 Sheet &rarr;</a>
      <a class="cmp-link" href="compare.html">Compare Models &rarr;</a>
      <div class="date-pill" id="runDate"></div>
    </div>
  </div>
  <div class="sub" id="subLine"></div>

  <div class="kpis" id="kpis"></div>

  <div class="loan-panel">
    <button class="loan-toggle" id="loanToggle" type="button">
      <span>Arion Gr&aelig;nt b&iacute;lal&aacute;n Estimator (ISK/mo)</span>
      <span class="muted" id="loanSummary"></span>
    </button>
    <div class="loan-body" id="loanBody">
      <div class="loan-grid">
        <div class="loan-field">
          <label><span>Down payment (min 20%)</span><strong id="dpVal"></strong></label>
          <input type="range" id="dpRange" min="20" max="80" step="5" />
          <div class="dp-presets" id="dpPresets">
            <button type="button" class="dp-btn" data-dp="20">20%</button>
            <button type="button" class="dp-btn" data-dp="30">30%</button>
            <button type="button" class="dp-btn" data-dp="40">40%</button>
            <button type="button" class="dp-btn" data-dp="50">50%</button>
          </div>
        </div>
        <div class="loan-field">
          <label><span>Loan term &amp; Arion EV rate</span><strong id="rateVal"></strong></label>
          <div class="term-btns" id="termBtns">
            <button type="button" class="term-btn" data-term="3">3 yr</button>
            <button type="button" class="term-btn" data-term="5">5 yr</button>
            <button type="button" class="term-btn" data-term="7">7 yr</button>
          </div>
          <div style="font-size:10.5px;color:#94a3b8;margin-top:6px;" id="rateHint"></div>
        </div>
      </div>
      <div class="tier-strip" id="tierStrip"></div>
    </div>
  </div>

  <div id="diffContainer"></div>

  <div class="controls">
    <div class="tabs" id="tabs">
      <button class="tab active" data-filter="all">All</button>
      <button class="tab" data-filter="starred">&#9733; Starred</button>
      <button class="tab" data-filter="primary">&le; 6.0M</button>
      <button class="tab" data-filter="used_demo">Used &amp; Demo</button>
      <button class="tab" data-filter="new_offer">New Offers</button>
    </div>
    <select class="sort-sel" id="sortSel" aria-label="Sort cars">
      <option value="priority">Sort: My Priority (#1 EV5)</option>
      <option value="savings">Sort: Biggest % Saved</option>
      <option value="price">Sort: Lowest Price</option>
      <option value="dom">Sort: Longest on Market</option>
      <option value="km">Sort: Lowest Mileage</option>
    </select>
  </div>

  <div id="cardsRoot"></div>
  <div class="hidden-bar" id="hiddenBar"></div>

  <div class="dealers">
    <div class="dealers-title">Direct Icelandic Dealer Showrooms</div>
    <div class="dealer-links">
      <a class="dealer-chip" href="https://notadir.is/" target="_blank" rel="noopener">Askja Notaðir (Kia/XPeng/Smart) &rarr;</a>
      <a class="dealer-chip" href="https://bilaland.is/" target="_blank" rel="noopener">Bílaland / BL (Hyundai/Nissan/Hongqi) &rarr;</a>
      <a class="dealer-chip" href="https://notadir.brimborg.is/" target="_blank" rel="noopener">Brimborg (Peugeot/Ford) &rarr;</a>
      <a class="dealer-chip" href="https://www.hekla.is/is/bilar/notadir-bilar" target="_blank" rel="noopener">Hekla (Skoda/VW) &rarr;</a>
    </div>
  </div>

  <div class="footer">
    <span>Tap any card to open listing &bull; Updated daily ~18:17 Iceland time</span>
    <span>2-crate target: 102 &times; 67.5 &times; 47 cm</span>
  </div>
</div>

<script>
const DATA = {data_json};
const LS_STAR = 'ev_watch_starred_v1';
const LS_HIDE = 'ev_watch_hidden_v1';
const LS_LOAN = 'ev_watch_loan_v3';

let starred = new Set(JSON.parse(localStorage.getItem(LS_STAR) || '[]'));
let hidden = new Set(JSON.parse(localStorage.getItem(LS_HIDE) || '[]'));
let showHidden = false;
let activeFilter = 'all';
let activeSort = 'priority';
const ARION_TIERS = DATA.loanDefaults.arion_tiers || [
  {{ min_down_pct: 50, ltv_label: '0–50% LTV', std_rate: 9.85, ev_rate: 9.25 }},
  {{ min_down_pct: 40, ltv_label: '51–60% LTV', std_rate: 10.60, ev_rate: 10.00 }},
  {{ min_down_pct: 30, ltv_label: '61–70% LTV', std_rate: 10.65, ev_rate: 10.05 }},
  {{ min_down_pct: 20, ltv_label: '71–80% LTV', std_rate: 10.85, ev_rate: 10.25 }}
];
let loan = Object.assign(
  {{ downPct: DATA.loanDefaults.down_payment_pct || 20, term: DATA.loanDefaults.term_years || 7 }},
  JSON.parse(localStorage.getItem(LS_LOAN) || '{{}}')
);
if (loan.downPct < 20) loan.downPct = 20;

function esc(s) {{
  return String(s ?? '').replace(/[&<>"']/g, m => ({{'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}}[m]));
}}

function activeArionTier(downPct) {{
  for (const t of ARION_TIERS) {{
    if (downPct >= t.min_down_pct) return t;
  }}
  return ARION_TIERS[ARION_TIERS.length - 1];
}}

function calcLoan(priceIsk) {{
  const downIsk = Math.round(priceIsk * (loan.downPct / 100));
  const principal = Math.max(0, priceIsk - downIsk);
  const tier = activeArionTier(loan.downPct);
  if (principal <= 0) return {{ monthly: 'Cash / 0 kr./mo', downTxt: `${{loan.downPct}}% down` }};
  const r = (tier.ev_rate / 100) / 12;
  const n = loan.term * 12;
  const pmt = r > 0 ? principal * (r * Math.pow(1 + r, n)) / (Math.pow(1 + r, n) - 1) : principal / n;
  const rounded = Math.round(pmt / 500) * 500;
  const downM = (downIsk / 1e6).toFixed(2);
  return {{
    monthly: `~${{rounded.toLocaleString('de-DE')}} kr./mo`,
    downTxt: `${{loan.downPct}}% down: ${{downM}}M`
  }};
}}

function syncLoanUI() {{
  const tier = activeArionTier(loan.downPct);
  document.getElementById('dpRange').value = loan.downPct;
  document.getElementById('dpVal').textContent = `${{loan.downPct}}% (${{100 - loan.downPct}}% loan)`;
  document.getElementById('rateVal').textContent = `${{tier.ev_rate.toFixed(2)}}% EV`;
  document.getElementById('rateHint').textContent =
    `Arion ${{tier.ltv_label}}: ${{tier.std_rate.toFixed(2)}}% std − 0.60% Grænt = ${{tier.ev_rate.toFixed(2)}}%`;
  document.getElementById('loanSummary').textContent =
    `${{loan.downPct}}% down · ${{loan.term}}y @ ${{tier.ev_rate.toFixed(2)}}%`;
  document.querySelectorAll('.term-btn').forEach(b => b.classList.toggle('active', Number(b.dataset.term) === loan.term));
  document.querySelectorAll('.dp-btn').forEach(b => b.classList.toggle('active', Number(b.dataset.dp) === loan.downPct));

  const ordered = [...ARION_TIERS].reverse();
  document.getElementById('tierStrip').innerHTML = ordered.map(t => {{
    const isAct = t.min_down_pct === tier.min_down_pct;
    const lbl = t.min_down_pct === 50 ? '50%+ down' : `${{t.min_down_pct}}–${{t.min_down_pct + 9}}% down`;
    return `<div class="tier-box ${{isAct ? 'active' : ''}}" data-dp="${{t.min_down_pct}}">
      <div class="tier-pct">${{lbl}}</div>
      <div class="tier-rate">${{t.ev_rate.toFixed(2)}}%</div>
      <div class="tier-std">std ${{t.std_rate.toFixed(2)}}%</div>
    </div>`;
  }}).join('');

  localStorage.setItem(LS_LOAN, JSON.stringify(loan));
}}

function renderHeader() {{
  document.getElementById('runDate').textContent = DATA.runDate;
  document.getElementById('subLine').textContent =
    `Pure Electric · AWD · Max ${{DATA.maxAgeMo || 36}} mo (${{DATA.cutoff}}) · ≤ ${{(DATA.maxKm/1000).toFixed(0)}}k km · Target ≤ 6.0M ISK (Tentative ≤ 8.5M) · Updated ${{DATA.runTimeUtc.slice(11,16)}} UTC`;

  const c = DATA.counts;
  const diffTxt = DATA.diff.isFirstRun ? 'BASE' : `+${{c.newToday}} / -${{c.removed}}`;
  const diffCls = (c.newToday > 0 || c.priceDrops > 0) ? 'emerald' : (c.removed > 0 ? 'rose' : 'cyan');
  document.getElementById('kpis').innerHTML = `
    <div class="kpi ${{c.usedPrimary > 0 ? 'glow' : ''}}">
      <div class="kpi-num emerald">${{c.usedPrimary}}</div>
      <div class="kpi-lbl">Target &le; 6M</div>
    </div>
    <div class="kpi">
      <div class="kpi-num amber">${{c.usedTentative}}</div>
      <div class="kpi-lbl">Used 6–8.5M</div>
    </div>
    <div class="kpi">
      <div class="kpi-num cyan">${{c.newOffers}}</div>
      <div class="kpi-lbl">New Offers</div>
    </div>
    <div class="kpi">
      <div class="kpi-num ${{diffCls}}">${{diffTxt}}</div>
      <div class="kpi-lbl">Daily Diff</div>
    </div>`;
}}

function renderDiff() {{
  const d = DATA.diff;
  const box = document.getElementById('diffContainer');
  const rows = [];
  if (d.isFirstRun) {{
    box.innerHTML = `<div class="diff-box"><div class="diff-title">Daily Changes</div>Baseline snapshot ready — tomorrow's 8:00 AM run will highlight new listings, price drops, and sold cars.</div>`;
    return;
  }}
  for (const it of d.newItems) {{
    const cls = it.tier === 'primary' ? 'emerald' : 'amber';
    rows.push(`<div class="diff-row"><span class="tag ${{cls}}">NEW</span><a class="diff-link" href="${{esc(it.url)}}" target="_blank" rel="noopener">${{esc(it.title)}}</a><span class="diff-price">${{esc(it.priceShort)}}</span></div>`);
  }}
  for (const ch of d.priceChanges) {{
    const cls = ch.delta < 0 ? 'emerald' : 'rose';
    const lbl = `${{ch.delta > 0 ? '+' : ''}}${{Math.round(ch.delta/1000)}}k`;
    rows.push(`<div class="diff-row"><span class="tag ${{cls}}">${{lbl}}</span><a class="diff-link" href="${{esc(ch.item.url)}}" target="_blank" rel="noopener">${{esc(ch.item.title)}}</a><span class="diff-price">${{esc(ch.newPrice)}}</span></div>`);
  }}
  for (const rem of d.removedItems) {{
    rows.push(`<div class="diff-row"><span class="tag rose">SOLD</span><span class="diff-link" style="text-decoration:line-through;color:#94a3b8">${{esc(rem.title)}}</span><span class="diff-price">${{esc(rem.price)}}</span></div>`);
  }}
  if (!rows.length) {{
    box.innerHTML = `<div class="diff-box"><div class="diff-title">Daily Changes</div>No new listings, price drops, or removals since yesterday. Tap any car below to view its live page.</div>`;
  }} else {{
    box.innerHTML = `<div class="diff-box hot"><div class="diff-title">Changed Since Yesterday (${{rows.length}})</div>${{rows.join('')}}</div>`;
  }}
}}

function sortList(arr) {{
  return [...arr].sort((a, b) => {{
    if (activeSort === 'savings') return (b.savedPct - a.savedPct) || (a.price - b.price);
    if (activeSort === 'price') return a.price - b.price || a.priority - b.priority;
    if (activeSort === 'dom') return (b.daysOnMarket - a.daysOnMarket) || (a.price - b.price);
    if (activeSort === 'km') {{
      const ka = a.km < 0 ? 999999 : a.km;
      const kb = b.km < 0 ? 999999 : b.km;
      return ka - kb || a.price - b.price;
    }}
    const sa = starred.has(a.uid) ? 0 : 1;
    const sb = starred.has(b.uid) ? 0 : 1;
    const ta = a.tier === 'primary' ? 0 : 1;
    const tb = b.tier === 'primary' ? 0 : 1;
    return sa - sb || ta - tb || a.priority - b.priority || a.price - b.price;
  }});
}}

function cardHtml(it) {{
  const isNew = it.category === 'new_offer';
  const isPrimary = it.tier === 'primary';
  const isStar = starred.has(it.uid);
  const isHid = hidden.has(it.uid);
  const pct = Math.min(100, Math.max(6, (it.price / DATA.tentativeCap) * 100));
  const mark = (DATA.primaryCap / DATA.tentativeCap) * 100;
  const prioCls = it.priority <= 3 ? `p${{it.priority}}` : 'p-other';
  const topPill = isNew
    ? `<span class="pill top new-offer">${{it.extra.toLowerCase().includes('grant') ? 'NEW · EV GRANT' : 'NEW OFFER'}}</span>`
    : `<span class="pill top ${{isPrimary ? 'primary' : 'tentative'}}">${{isPrimary ? 'TARGET <=6M' : 'TENTATIVE'}}</span>`;
  const priceCls = isNew ? 'new-offer' : (isPrimary ? 'primary' : 'tentative');

  const metaParts = [it.kmShort, it.dealer];
  if (it.listedInfo) metaParts.push(it.listedInfo.split(' · ')[0]);
  if (isNew && it.extra) metaParts.push(it.extra);

  // New-price savings + days on market + tracked price drops
  const dealPills = [];
  if (!isNew && it.savedLabel) {{
    const sCls = it.savedPct >= 10 ? 'good' : (it.savedPct > 0 ? 'mid' : 'warn');
    dealPills.push(`<span class="deal-pill ${{sCls}}">${{esc(it.savedLabel)}}</span>`);
  }}
  if (!isNew && it.daysOnMarket > 0) {{
    dealPills.push(`<span class="deal-pill dom">${{it.daysOnMarket}}d on market</span>`);
  }}
  if (it.priceDropIsk > 0) {{
    dealPills.push(`<span class="deal-pill drop">Down ${{Math.round(it.priceDropIsk/1000)}}k tracked</span>`);
  }}

  const cpWarn = it.carplay && it.carplay.toLowerCase().includes('no carplay');
  const hudLower = (it.hud || '').toLowerCase();
  const hudPlus = Boolean(it.hud) && !hudLower.includes('no head-up') && !hudLower.includes('optional');
  const specs = [
    it.clearance ? `<span class="spec">Clearance: ${{esc(it.clearance)}}</span>` : '',
    it.boot ? `<span class="spec">Boot: ${{esc(it.boot)}}</span>` : '',
    it.audio ? `<span class="spec">Audio: ${{esc(it.audio)}}</span>` : '',
    it.carplay ? `<span class="spec ${{cpWarn ? 'warn' : ''}}">${{esc(it.carplay)}}</span>` : '',
    it.hud ? `<span class="spec ${{hudPlus ? 'plus' : ''}}">${{esc(it.hud)}}</span>` : '',
  ].filter(Boolean).join('');

  const loanEst = calcLoan(it.price);

  return `
    <a class="car-card ${{isPrimary && !isNew ? 'primary' : ''}} ${{isStar ? 'starred' : ''}}" href="${{esc(it.url)}}" target="_blank" rel="noopener">
      <div class="thumb">
        <img src="${{esc(it.image)}}" alt="${{esc(it.title)}}" referrerpolicy="no-referrer" onerror="this.onerror=null;this.src='${{esc(it.fallbackImage)}}'" />
        ${{topPill}}
        <span class="pill bot ${{prioCls}}">${{esc(it.priorityLabel)}}</span>
        <div class="card-actions">
          <button type="button" class="act-btn ${{isStar ? 'starred' : ''}}" data-action="star" data-uid="${{esc(it.uid)}}" title="Star favorite">&#9733;</button>
          <button type="button" class="act-btn" data-action="hide" data-uid="${{esc(it.uid)}}" title="${{isHid ? 'Restore car' : 'Hide car'}}">${{isHid ? '&#8634;' : '&times;'}}</button>
        </div>
      </div>
      <div class="body">
        <div>
          <div class="top-row">
            <div class="title">${{esc(it.title)}}</div>
            <div class="price-col">
              <div class="price ${{priceCls}}">${{esc(it.priceShort)}}</div>
              <div class="monthly">${{esc(loanEst.monthly)}}</div>
              <div class="down-sub">${{esc(loanEst.downTxt)}}</div>
            </div>
          </div>
          <div class="meta">${{esc(metaParts.filter(Boolean).join(' · '))}}</div>
          ${{dealPills.length ? `<div class="deal-badges">${{dealPills.join('')}}</div>` : ''}}
        </div>
        <div class="bar-wrap">
          <div class="bar-track">
            <div class="bar-fill ${{isPrimary ? 'primary' : 'tentative'}}" style="width:${{pct.toFixed(1)}}%"></div>
            <div class="bar-marker" style="left:${{mark.toFixed(1)}}%"></div>
          </div>
          <div class="bar-labels"><span>0</span><span class="bar-target" style="left:${{mark.toFixed(1)}}%">6M target</span><span>8.5M</span></div>
        </div>
        <div class="specs">${{specs}}</div>
        <div class="cta">View listing on ${{esc(it.source)}} &rarr;</div>
      </div>
    </a>`;
}}

function renderCards() {{
  const root = document.getElementById('cardsRoot');
  const visibleItems = showHidden ? DATA.items.filter(x => hidden.has(x.uid)) : DATA.items.filter(x => !hidden.has(x.uid));

  let filtered = visibleItems;
  if (!showHidden) {{
    if (activeFilter === 'starred') filtered = visibleItems.filter(x => starred.has(x.uid));
    else if (activeFilter === 'primary') filtered = visibleItems.filter(x => x.tier === 'primary');
    else if (activeFilter === 'used_demo') filtered = visibleItems.filter(x => x.category === 'used_demo');
    else if (activeFilter === 'new_offer') filtered = visibleItems.filter(x => x.category === 'new_offer');
  }}

  if (!filtered.length) {{
    root.innerHTML = `<div class="empty">${{showHidden ? 'No hidden cars.' : 'No cars currently match this filter.'}}</div>`;
  }} else if (activeFilter === 'all' && !showHidden) {{
    const used = sortList(filtered.filter(x => x.category === 'used_demo'));
    const news = sortList(filtered.filter(x => x.category === 'new_offer'));
    let html = '';
    html += `<div class="sec-hdr"><span>Used &amp; Demo AWD (${{used.length}})</span><span>#1 EV5 &bull; #2 Enyaq &bull; #3 Ioniq 5 &bull; #4 ID.4</span></div>`;
    html += used.length ? `<div class="list">${{used.map(cardHtml).join('')}}</div>` : `<div class="empty">No used/demo AWD EVs under 8.5M right now.</div>`;
    html += `<div class="sec-hdr"><span>New / EV-Grant Dealer Offers (${{news.length}})</span><span>veldurafbil.is</span></div>`;
    html += `<div class="list">${{news.map(cardHtml).join('')}}</div>`;
    root.innerHTML = html;
  }} else {{
    const hdr = showHidden ? `<div class="sec-hdr"><span>Hidden Cars (${{filtered.length}})</span><span>Tap &#8634; to restore</span></div>` : '';
    root.innerHTML = hdr + `<div class="list">${{sortList(filtered).map(cardHtml).join('')}}</div>`;
  }}

  // Update hidden toggle bar
  const hiddenCount = DATA.items.filter(x => hidden.has(x.uid)).length;
  const hBar = document.getElementById('hiddenBar');
  if (hiddenCount > 0 || showHidden) {{
    hBar.innerHTML = `<button type="button" class="hidden-btn" id="toggleHiddenBtn">${{showHidden ? 'Back to active cars' : `Show hidden cars (${{hiddenCount}})`}}</button>`;
  }} else {{
    hBar.innerHTML = '';
  }}
}}

document.getElementById('cardsRoot').addEventListener('click', e => {{
  const btn = e.target.closest('.act-btn');
  if (!btn) return;
  e.preventDefault();
  e.stopPropagation();
  const uid = btn.dataset.uid;
  if (btn.dataset.action === 'star') {{
    if (starred.has(uid)) starred.delete(uid); else starred.add(uid);
    localStorage.setItem(LS_STAR, JSON.stringify([...starred]));
  }} else if (btn.dataset.action === 'hide') {{
    if (hidden.has(uid)) hidden.delete(uid); else hidden.add(uid);
    localStorage.setItem(LS_HIDE, JSON.stringify([...hidden]));
    if (showHidden && hidden.size === 0) showHidden = false;
  }}
  renderCards();
}});

document.getElementById('hiddenBar').addEventListener('click', e => {{
  if (e.target.id === 'toggleHiddenBtn') {{
    showHidden = !showHidden;
    renderCards();
  }}
}});

document.getElementById('tabs').addEventListener('click', e => {{
  const btn = e.target.closest('.tab');
  if (!btn) return;
  showHidden = false;
  document.querySelectorAll('.tab').forEach(b => b.classList.remove('active'));
  btn.classList.add('active');
  activeFilter = btn.dataset.filter;
  renderCards();
}});

document.getElementById('sortSel').addEventListener('change', e => {{
  activeSort = e.target.value;
  renderCards();
}});

document.getElementById('loanToggle').addEventListener('click', () => {{
  document.getElementById('loanBody').classList.toggle('open');
}});
document.getElementById('dpRange').addEventListener('input', e => {{
  loan.downPct = Number(e.target.value); syncLoanUI(); renderCards();
}});
document.getElementById('dpPresets').addEventListener('click', e => {{
  const b = e.target.closest('.dp-btn');
  if (!b) return;
  loan.downPct = Number(b.dataset.dp); syncLoanUI(); renderCards();
}});
document.getElementById('tierStrip').addEventListener('click', e => {{
  const box = e.target.closest('.tier-box');
  if (!box) return;
  loan.downPct = Number(box.dataset.dp); syncLoanUI(); renderCards();
}});
document.getElementById('termBtns').addEventListener('click', e => {{
  const b = e.target.closest('.term-btn');
  if (!b) return;
  loan.term = Number(b.dataset.term); syncLoanUI(); renderCards();
}});

syncLoanUI();
renderHeader();
renderDiff();
renderCards();
</script>
</body>
</html>
"""


def build_a4_sheet_page(
    listings: list[Listing],
    diff: dict[str, Any],
    history: dict[str, dict[str, Any]],
    benchmarks: dict[str, int],
    thumb_map: dict[str, str],
    cfg: dict[str, Any],
    run_date: str,
    run_time_utc: str,
) -> str:
    """One-page A4 Dark Mode watchlist comparison: 1 smart row per watched model."""
    primary_cap = cfg["primary_max_price_isk"]
    tentative_cap = cfg["tentative_max_price_isk"]
    cut_y, cut_m = rolling_cutoff(cfg["max_age_months"])
    loan_defaults = cfg.get("loan_defaults") or {
        "bank_label": "Arion Grænt bílalán",
        "down_payment_pct": 20,
        "term_years": 7,
        "ev_discount_pct": 0.6,
        "arion_tiers": [
            {"min_down_pct": 50, "ltv_label": "0–50% LTV", "std_rate": 9.85, "ev_rate": 9.25},
            {"min_down_pct": 40, "ltv_label": "51–60% LTV", "std_rate": 10.60, "ev_rate": 10.00},
            {"min_down_pct": 30, "ltv_label": "61–70% LTV", "std_rate": 10.65, "ev_rate": 10.05},
            {"min_down_pct": 20, "ltv_label": "71–80% LTV", "std_rate": 10.85, "ev_rate": 10.25},
        ],
    }

    used_by_model: dict[str, list[Listing]] = {}
    new_by_model: dict[str, list[Listing]] = {}
    for it in listings:
        if it.category == "used_demo":
            used_by_model.setdefault(it.model_group, []).append(it)
        elif it.category == "new_offer":
            new_by_model.setdefault(it.model_group, []).append(it)

    model_rows: list[dict[str, Any]] = []
    for m in cfg.get("target_models", []):
        name = m["name"]
        prio = int(m.get("priority", 10))
        prio_label = m.get("priority_label") or ""
        best_trim = m.get("best_trim") or ""
        trims_note = m.get("trims_note") or ""
        dealer_is = m.get("dealer_is") or ""
        range_km = int(m.get("range_km") or 0)
        crate_fit = m.get("crate_fit") or ""

        # Live new-offer & benchmark pricing
        cfg_new = int(m.get("new_price_isk") or 0)
        trim_prices = [int(v) for v in (m.get("trim_new_prices") or {}).values() if v]
        live_new = new_by_model.get(name, [])
        live_new_prices = [x.price_isk for x in live_new if x.price_isk > 0]

        all_new_candidates = ([cfg_new] if cfg_new else []) + live_new_prices
        new_price_low = min(all_new_candidates) if all_new_candidates else 0
        new_price_high = max(([cfg_new] if cfg_new else []) + trim_prices + live_new_prices) if (all_new_candidates or trim_prices) else 0
        # Reference new price for the recommended trim
        rec_new_price = new_price_low
        if trim_prices and best_trim:
            bt_l = best_trim.lower()
            for tk, tv in (m.get("trim_new_prices") or {}).items():
                if tk.lower() in bt_l:
                    rec_new_price = int(tv)
                    break

        # Live used / demo average price
        live_used = used_by_model.get(name, [])
        used_count = len(live_used)
        if used_count:
            used_prices = [x.price_isk for x in live_used]
            avg_used = int(round(sum(used_prices) / used_count))
            min_used = min(used_prices)
            max_used = max(used_prices)
            kms = [x.mileage_km for x in live_used if x.mileage_km is not None]
            avg_km = int(round(sum(kms) / len(kms))) if kms else -1
            cheapest = min(live_used, key=lambda x: x.price_isk)
            best_url = cheapest.url
            # Compute average savings vs each listing's exact trim new price
            sav_pcts = []
            for x in live_used:
                s = compute_savings(x, benchmarks, cfg)
                if s["new_price"] > 0:
                    sav_pcts.append(((s["new_price"] - x.price_isk) / s["new_price"]) * 100.0)
            avg_saved_pct = round(sum(sav_pcts) / len(sav_pcts), 1) if sav_pcts else 0.0
            ref_for_delta = rec_new_price or new_price_low
            avg_saved_isk = max(0, ref_for_delta - avg_used) if ref_for_delta else 0
        else:
            avg_used = 0
            min_used = 0
            max_used = 0
            avg_km = -1
            best_url = min(live_new, key=lambda x: x.price_isk).url if live_new else ""
            avg_saved_pct = 0.0
            avg_saved_isk = 0

        # Smart Head-Up Display value for the recommended single trim
        hud_val = m.get("hud", "")
        hud_trims = m.get("hud_trims") or []
        if hud_trims and m.get("hud_when_trim") and best_trim:
            bt_l = best_trim.lower()
            if any(re.search(rf"\b{re.escape(tk.lower())}\b", bt_l) for tk in hud_trims):
                hud_val = m["hud_when_trim"]

        cp_val = m.get("carplay", "")
        cp_new_order = m.get("carplay_new_order", "")

        model_rows.append({
            "id": re.sub(r"[^a-z0-9]+", "-", name.lower()).strip("-"),
            "name": name,
            "priority": prio,
            "priorityLabel": prio_label,
            "overallScore": int(m.get("overall_score") or 0),
            "myFitScore": int(m.get("my_fit_score") or 0),
            "bestTrim": best_trim,
            "trimsNote": trims_note,
            "dealer": dealer_is,
            "rangeKm": range_km,
            "clearance": m.get("clearance", ""),
            "boot": m.get("boot", ""),
            "crateFit": crate_fit,
            "audio": m.get("audio", ""),
            "carplay": cp_val,
            "carplayNote": cp_new_order,
            "hud": hud_val,
            "newPrice": new_price_low,
            "newPriceShort": fmt_isk_short(new_price_low) if new_price_low else "",
            "newPriceHigh": new_price_high,
            "newPriceHighShort": fmt_isk_short(new_price_high) if new_price_high and new_price_high > new_price_low else "",
            "avgUsed": avg_used,
            "avgUsedShort": fmt_isk_short(avg_used) if avg_used else "",
            "minUsed": min_used,
            "minUsedShort": fmt_isk_short(min_used) if min_used else "",
            "maxUsed": max_used,
            "usedCount": used_count,
            "newOfferCount": len(live_new),
            "avgKm": avg_km,
            "avgSavedPct": avg_saved_pct,
            "avgSavedIsk": avg_saved_isk,
            "bestUrl": best_url,
        })

    # Default order: Priority (#1 EV5, #2 Ioniq 5, #3 ID.4), then My Fit score desc, then price
    model_rows.sort(key=lambda r: (
        r["priority"],
        -(r["myFitScore"] or 0),
        r["avgUsed"] if r["avgUsed"] else (r["newPrice"] or 99_000_000),
    ))

    payload = {
        "runDate": run_date,
        "runTimeUtc": run_time_utc,
        "primaryCap": primary_cap,
        "tentativeCap": tentative_cap,
        "maxKm": cfg["max_mileage_km"],
        "maxAgeMo": cfg["max_age_months"],
        "cutoff": f"{cut_y}-{cut_m:02d}+",
        "loanDefaults": loan_defaults,
        "models": model_rows,
    }
    data_json = json.dumps(payload, ensure_ascii=False).replace("</", "<\\/")

    return f"""<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8" />
<meta name="viewport" content="width=device-width, initial-scale=1" />
<title>Iceland AWD EV Watch — One-Page A4 Model Comparison</title>
<style>
  :root {{
    --desk: #070d19;
    --sheet: #0f172a;
    --sheet-grad: linear-gradient(180deg, #111c33 0%, #0f172a 100%);
    --ink: #f1f5f9;
    --muted: #94a3b8;
    --subtle: #64748b;
    --line: #1e293b;
    --row-alt: #131f36;
    --row-hover: #1b2a47;
    --emerald: #34d399;
    --emerald-bg: rgba(16,185,129,0.14);
    --emerald-bd: rgba(52,211,153,0.42);
    --amber: #fbbf24;
    --amber-bg: rgba(245,158,11,0.14);
    --amber-bd: rgba(251,191,36,0.42);
    --rose: #fda4af;
    --rose-bg: rgba(225,29,72,0.20);
    --rose-bd: rgba(251,113,133,0.48);
    --blue: #38bdf8;
    --blue-bg: rgba(56,189,248,0.13);
    --blue-bd: rgba(56,189,248,0.40);
    --purple: #d8b4fe;
    --purple-bg: rgba(168,85,247,0.16);
    --purple-bd: rgba(192,132,252,0.42);
    --chip-bg: #1e293b;
    --chip-bd: #334155;
    --thead: #0b1220;
    --thead-ink: #cbd5e1;
  }}
  body.light {{
    --desk: #e2e8f0;
    --sheet: #ffffff;
    --sheet-grad: #ffffff;
    --ink: #0f172a;
    --muted: #475569;
    --subtle: #64748b;
    --line: #cbd5e1;
    --row-alt: #f8fafc;
    --row-hover: #eff6ff;
    --emerald: #047857;
    --emerald-bg: #ecfdf5;
    --emerald-bd: #6ee7b7;
    --amber: #b45309;
    --amber-bg: #fffbeb;
    --amber-bd: #fcd34d;
    --rose: #b91c1c;
    --rose-bg: #fef2f2;
    --rose-bd: #fca5a5;
    --blue: #0369a1;
    --blue-bg: #f0f9ff;
    --blue-bd: #7dd3fc;
    --purple: #6b21a8;
    --purple-bg: #f3e8ff;
    --purple-bd: #c084fc;
    --chip-bg: #f1f5f9;
    --chip-bd: #cbd5e1;
    --thead: #0f172a;
    --thead-ink: #f8fafc;
  }}
  * {{ box-sizing: border-box; margin: 0; padding: 0; }}
  body {{
    font-family: -apple-system, BlinkMacSystemFont, "Segoe UI", Roboto, Helvetica, Arial, sans-serif;
    background: var(--desk);
    color: var(--ink);
    padding: 12px;
    line-height: 1.25;
  }}

  /* Screen-only control toolbar */
  .toolbar {{
    max-width: 1200px;
    margin: 0 auto 8px;
    display: flex;
    flex-wrap: wrap;
    align-items: center;
    justify-content: space-between;
    gap: 8px;
    background: #0f172a;
    color: #f8fafc;
    padding: 8px 12px;
    border-radius: 10px;
    border: 1px solid #1e293b;
    box-shadow: 0 4px 16px rgba(0,0,0,0.35);
  }}
  .tb-group {{ display: flex; flex-wrap: wrap; align-items: center; gap: 6px; }}
  .nav-btn, .tab-btn, .mini-btn, .print-btn {{
    font-family: inherit;
    font-size: 11.5px;
    font-weight: 700;
    border-radius: 999px;
    padding: 5px 10px;
    cursor: pointer;
    text-decoration: none;
    border: 1px solid #334155;
    background: #1e293b;
    color: #cbd5e1;
    white-space: nowrap;
  }}
  .nav-btn:hover, .tab-btn:hover, .mini-btn:hover {{ border-color: #38bdf8; color: #fff; }}
  .tab-btn.active {{ background: #38bdf8; border-color: #38bdf8; color: #082f49; }}
  .mini-btn.active {{ background: #10b981; border-color: #10b981; color: #052e16; }}
  .print-btn {{
    background: linear-gradient(135deg, #10b981, #0ea5e9);
    border: none;
    color: #042f2e;
    padding: 6px 13px;
  }}
  .print-btn:hover {{ filter: brightness(1.08); }}
  .tb-sep {{ width: 1px; height: 18px; background: #334155; margin: 0 2px; }}
  .tb-label {{ font-size: 10.5px; color: #94a3b8; font-weight: 700; text-transform: uppercase; letter-spacing: 0.4px; }}

  /* A4 Landscape Sheet Container */
  .a4-sheet {{
    width: 100%;
    max-width: 1200px;
    margin: 0 auto;
    background: var(--sheet-grad);
    border-radius: 10px;
    box-shadow: 0 12px 32px rgba(0,0,0,0.45);
    padding: 11px 12px 10px;
    border: 1px solid var(--line);
  }}
  .sheet-hdr {{
    display: flex;
    justify-content: space-between;
    align-items: flex-end;
    gap: 10px;
    padding-bottom: 8px;
    border-bottom: 1.5px solid var(--line);
    margin-bottom: 8px;
    flex-wrap: wrap;
  }}
  .sheet-kicker {{
    font-size: 9.5px;
    font-weight: 800;
    letter-spacing: 1.1px;
    text-transform: uppercase;
    color: var(--blue);
  }}
  .sheet-title {{
    font-size: 18px;
    font-weight: 800;
    letter-spacing: -0.3px;
    line-height: 1.15;
    margin-top: 2px;
  }}
  .sheet-sub {{
    font-size: 10.5px;
    color: var(--muted);
    margin-top: 2px;
  }}
  .sheet-meta {{
    text-align: right;
    font-size: 10.5px;
    color: var(--muted);
    line-height: 1.38;
  }}
  .sheet-meta strong {{ color: var(--ink); }}

  /* Compact KPI ribbon */
  .kpi-strip {{
    display: flex;
    flex-wrap: wrap;
    gap: 7px;
    margin-bottom: 8px;
    font-size: 10.5px;
  }}
  .kpi-pill {{
    background: var(--row-alt);
    border: 1px solid var(--line);
    border-radius: 6px;
    padding: 4px 8px;
    display: flex;
    align-items: center;
    gap: 5px;
    color: var(--muted);
  }}
  .kpi-pill b {{ font-size: 11.5px; color: var(--ink); }}
  .kpi-pill.green {{ background: var(--emerald-bg); border-color: var(--emerald-bd); color: var(--emerald); }}
  .kpi-pill.green b {{ color: var(--emerald); }}

  /* Dense One-Page Model Table */
  .tbl-wrap {{ width: 100%; overflow-x: auto; }}
  table {{
    width: 100%;
    border-collapse: collapse;
    font-size: 10.2px;
    table-layout: auto;
  }}
  thead th {{
    background: var(--thead);
    color: var(--thead-ink);
    font-size: 8.6px;
    font-weight: 800;
    text-transform: uppercase;
    letter-spacing: 0.35px;
    padding: 5.5px 4px;
    text-align: left;
    line-height: 1.2;
    cursor: pointer;
    user-select: none;
    border-bottom: 1.5px solid var(--line);
  }}
  thead th:hover {{ color: #38bdf8; }}
  thead th.sorted::after {{ content: " ▼"; font-size: 8px; color: #38bdf8; }}
  thead th.sorted.asc::after {{ content: " ▲"; font-size: 8px; color: #38bdf8; }}
  thead th.num, tbody td.num {{ text-align: right; }}
  thead th.ctr, tbody td.ctr {{ text-align: center; }}

  tbody tr {{
    border-bottom: 1px solid var(--line);
    transition: background 0.12s ease;
  }}
  tbody tr:nth-child(even) {{ background: var(--row-alt); }}
  tbody tr:hover {{ background: var(--row-hover); }}
  tbody tr.fav-row {{ background: rgba(56,189,248,0.07); }}
  tbody tr.primary-row {{ background: var(--emerald-bg); }}
  tbody td {{
    padding: 4.5px 4px;
    vertical-align: middle;
  }}

  .star-btn {{
    background: none;
    border: none;
    cursor: pointer;
    font-size: 13px;
    color: #475569;
    line-height: 1;
    padding: 1px 2px;
  }}
  .star-btn.on {{ color: #f59e0b; }}
  .prio-tag {{
    display: inline-block;
    font-size: 8.5px;
    font-weight: 800;
    padding: 1px 4px;
    border-radius: 3px;
    margin-left: 2px;
    vertical-align: middle;
  }}
  .prio-1 {{ background: var(--amber-bg); color: var(--amber); border: 1px solid var(--amber-bd); }}
  .prio-2 {{ background: var(--blue-bg); color: var(--blue); border: 1px solid var(--blue-bd); }}
  .prio-3 {{ background: var(--purple-bg); color: var(--purple); border: 1px solid var(--purple-bd); }}
  .prio-4 {{ background: var(--emerald-bg); color: var(--emerald); border: 1px solid var(--emerald-bd); }}
  .prio-other {{ background: var(--chip-bg); color: var(--muted); border: 1px solid var(--chip-bd); }}

  .model-name {{
    color: var(--ink);
    font-weight: 800;
    font-size: 10.8px;
    line-height: 1.2;
  }}
  .model-link {{
    color: inherit;
    text-decoration: none;
  }}
  .model-link:hover {{ color: var(--blue); text-decoration: underline; }}
  .trim-line {{
    font-size: 8.8px;
    color: var(--muted);
    margin-top: 1.5px;
    line-height: 1.22;
    max-width: 175px;
  }}
  .spk-cell {{
    font-size: 9.6px;
    line-height: 1.22;
    max-width: 105px;
  }}
  .sub-badge {{ margin-top: 2px; }}
  .trim-chip {{
    color: var(--blue);
    font-weight: 700;
  }}

  .price-val {{ font-weight: 800; font-size: 11.2px; white-space: nowrap; }}
  .price-val.target {{ color: var(--emerald); }}
  .price-val.over {{ color: var(--muted); }}
  .sub-num {{ font-size: 9px; color: var(--muted); white-space: nowrap; margin-top: 1px; }}
  .live-link {{
    color: var(--blue);
    text-decoration: none;
    font-weight: 700;
  }}
  .live-link:hover {{ text-decoration: underline; }}

  .range-val {{ font-weight: 800; white-space: nowrap; }}
  .range-hi {{ color: var(--emerald); }}
  .range-mid {{ color: var(--blue); }}
  .range-lo {{ color: var(--amber); }}

  .badge {{
    display: inline-block;
    font-size: 9.2px;
    font-weight: 700;
    padding: 1.5px 5px;
    border-radius: 4px;
    white-space: nowrap;
    border: 1px solid var(--chip-bd);
    background: var(--chip-bg);
    color: var(--ink);
  }}
  .b-green {{ background: var(--emerald-bg); border-color: var(--emerald-bd); color: var(--emerald); }}
  .b-amber {{ background: var(--amber-bg); border-color: var(--amber-bd); color: var(--amber); }}
  .b-red {{ background: #dc2626; border-color: #f87171; color: #ffffff; font-weight: 800; }}
  .b-rose {{ background: var(--rose-bg); border-color: var(--rose-bd); color: var(--rose); }}
  .b-blue {{ background: var(--blue-bg); border-color: var(--blue-bd); color: var(--blue); }}
  .b-muted {{ color: var(--subtle); background: transparent; border-color: var(--line); font-weight: 600; }}

  .sheet-ftr {{
    margin-top: 8px;
    padding-top: 6px;
    border-top: 1px solid var(--line);
    display: flex;
    justify-content: space-between;
    flex-wrap: wrap;
    gap: 6px;
    font-size: 9.5px;
    color: var(--subtle);
  }}
  .empty-row {{ text-align: center; padding: 24px; color: var(--muted); font-size: 13px; }}

  /* Exact A4 Landscape Print Styling */
  @page {{
    size: A4 landscape;
    margin: 6mm;
  }}
  @media print {{
    body {{
      padding: 0 !important;
      -webkit-print-color-adjust: exact !important;
      print-color-adjust: exact !important;
    }}
    .no-print {{ display: none !important; }}
    .a4-sheet {{
      max-width: none !important;
      width: 100% !important;
      box-shadow: none !important;
      border-radius: 0 !important;
      padding: 6px 8px !important;
    }}
    .sheet-title {{ font-size: 15px; }}
    .sheet-hdr {{ padding-bottom: 5px; margin-bottom: 5px; }}
    .kpi-strip {{ margin-bottom: 5px; gap: 5px; font-size: 9.2px; }}
    .kpi-pill {{ padding: 2.5px 6px; }}
    table {{ font-size: 9px !important; }}
    thead th {{ padding: 4px 4px !important; font-size: 8px !important; }}
    tbody td {{ padding: 3.6px 4px !important; }}
    .model-name {{ font-size: 9.5px !important; }}
    .trim-line {{ font-size: 7.8px !important; max-width: 195px !important; }}
    .price-val {{ font-size: 9.4px !important; }}
    .sub-num {{ font-size: 7.8px !important; }}
    .badge {{ font-size: 7.8px !important; padding: 1px 4px !important; }}
    tr {{ page-break-inside: avoid; }}
  }}
</style>
</head>
<body>

<div class="toolbar no-print">
  <div class="tb-group">
    <a class="nav-btn" href="./">&larr; Live Listings</a>
    <a class="nav-btn" href="compare.html">Model Matrix</a>
    <span class="tb-sep"></span>
    <button type="button" class="tab-btn active" data-filter="all" id="tabAll">All Models (17)</button>
    <button type="button" class="tab-btn" data-filter="used" id="tabUsed">Used Available</button>
    <button type="button" class="tab-btn" data-filter="budget">&le; 6.5M</button>
    <button type="button" class="tab-btn" data-filter="fav">Top Picks</button>
    <button type="button" class="tab-btn" data-filter="starred">&#9733; Starred</button>
    <button type="button" class="tab-btn" data-filter="carplay">Has CarPlay</button>
    <button type="button" class="tab-btn" data-filter="hud">Head-Up Display</button>
  </div>
  <div class="tb-group">
    <span class="tb-label">Arion</span>
    <button type="button" class="mini-btn" data-dp="20">20%</button>
    <button type="button" class="mini-btn" data-dp="30">30%</button>
    <button type="button" class="mini-btn" data-dp="40">40%</button>
    <button type="button" class="mini-btn" data-dp="50">50%</button>
    <span class="tb-sep"></span>
    <button type="button" class="mini-btn" data-term="3">3y</button>
    <button type="button" class="mini-btn" data-term="5">5y</button>
    <button type="button" class="mini-btn" data-term="7">7y</button>
    <span class="tb-sep"></span>
    <button type="button" class="nav-btn" id="basisBtn" title="Toggle whether monthly payment uses Avg Used price or New price">Loan: Avg Used</button>
    <button type="button" class="nav-btn" id="themeBtn">Light Mode</button>
    <button type="button" class="print-btn" id="printBtn">Print / Save A4 PDF</button>
  </div>
</div>

<div class="a4-sheet" id="a4Sheet">
  <div class="sheet-hdr">
    <div>
      <div class="sheet-kicker">Iceland AWD Electric SUV Watch &bull; One-Page A4 Model Sheet</div>
      <div class="sheet-title" id="sheetTitle">AWD Electric SUV Watchlist (17 Models)</div>
      <div class="sheet-sub">1 smart row per model (best-fit AWD trim picked automatically) &bull; New price vs live average Iceland sale price</div>
    </div>
    <div class="sheet-meta" id="sheetMeta"></div>
  </div>

  <div class="kpi-strip" id="kpiStrip"></div>

  <div class="tbl-wrap">
    <table>
      <thead>
        <tr>
          <th class="ctr" data-sort="priority" title="Sort by priority & star">&#9733;</th>
          <th data-sort="name">Model &amp; Smart Trim</th>
          <th class="ctr" data-sort="myFit" title="My Fit weighted score (Audio + IT/CarPlay/ADAS/360/Head-Up Display + Boot + Snow + Range)">My<br/>Fit</th>
          <th class="num" data-sort="newPrice">New<br/>(ISK)</th>
          <th class="num" data-sort="avgUsed">Avg Sale<br/>(ISK)</th>
          <th class="num" data-sort="loan" id="loanColHdr">Arion<br/>20%/7y</th>
          <th class="num" data-sort="range">Range</th>
          <th class="ctr" data-sort="clearance">Snow</th>
          <th data-sort="boot">Boot /<br/>2 Crates</th>
          <th data-sort="audio">Speakers</th>
          <th class="ctr" data-sort="carplay">CarPlay</th>
          <th class="ctr" data-sort="hud">Head-Up<br/>Display</th>
        </tr>
      </thead>
      <tbody id="sheetBody"></tbody>
    </table>
  </div>

  <div class="sheet-ftr">
    <span>2-crate target: 2&times; Nomad Aviation Carrier M (102 &times; 67.5 &times; 47 cm) &bull; Click any column header to sort &bull; Click live count to open best listing</span>
    <span id="sheetFooterRight"></span>
  </div>
</div>

<script>
const DATA = {data_json};
const LS_MSTAR = 'ev_watch_model_starred_v1';
const LS_LOAN = 'ev_watch_loan_v3';
const LS_LIGHT = 'ev_watch_sheet_light_v2';

let starred = new Set(JSON.parse(localStorage.getItem(LS_MSTAR) || '[]'));

const DEFAULT_TIERS = [
  {{ min_down_pct: 50, ltv_label: '0-50% LTV', std_rate: 9.85, ev_rate: 9.25 }},
  {{ min_down_pct: 40, ltv_label: '51-60% LTV', std_rate: 10.60, ev_rate: 10.00 }},
  {{ min_down_pct: 30, ltv_label: '61-70% LTV', std_rate: 10.65, ev_rate: 10.05 }},
  {{ min_down_pct: 20, ltv_label: '71-80% LTV', std_rate: 10.85, ev_rate: 10.25 }}
];
const ARION_TIERS = (DATA.loanDefaults && DATA.loanDefaults.arion_tiers) || DEFAULT_TIERS;

function getArionTier(downPct) {{
  for (const t of ARION_TIERS) {{
    if (downPct >= t.min_down_pct) return t;
  }}
  return ARION_TIERS[ARION_TIERS.length - 1];
}}

const savedLoan = JSON.parse(localStorage.getItem(LS_LOAN) || 'null') || {{}};
let loan = {{
  downPct: Math.max(20, Math.min(80, Number(savedLoan.downPct ?? DATA.loanDefaults.down_payment_pct ?? 20))),
  term: [3, 5, 7].includes(Number(savedLoan.term)) ? Number(savedLoan.term) : (DATA.loanDefaults.term_years || 7)
}};

let loanBasis = 'used'; // 'used' (avg used if available, else new) | 'new' (always new price)
let activeFilter = 'all';
let sortKey = 'priority';
let sortDir = 1;

function esc(s) {{
  return String(s ?? '').replace(/[&<>"']/g, m => ({{'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}}[m]));
}}

function effectiveLoanPrice(m) {{
  if (loanBasis === 'new') return m.newPrice || m.avgUsed || 0;
  return m.avgUsed || m.newPrice || 0;
}}

function calcMonthly(priceIsk) {{
  if (!priceIsk) return 0;
  const tier = getArionTier(loan.downPct);
  const principal = priceIsk * (1 - loan.downPct / 100);
  const r = (tier.ev_rate / 100) / 12;
  const n = loan.term * 12;
  if (principal <= 0 || n <= 0) return 0;
  if (r <= 0) return Math.round(principal / n);
  return Math.round(principal * (r * Math.pow(1 + r, n)) / (Math.pow(1 + r, n) - 1));
}}

function fmtMoK(isk) {{
  if (!isk) return '—';
  return `~${{Math.round(isk / 1000)}}k/mo`;
}}

function fmtDownM(priceIsk) {{
  if (!priceIsk) return '';
  return `${{((priceIsk * loan.downPct / 100) / 1_000_000).toFixed(2)}}M`;
}}

function parseMm(s) {{
  const m = String(s || '').match(/(\\d+)\\s*mm/i);
  return m ? parseInt(m[1], 10) : 0;
}}

function stripIsk(s) {{
  return String(s || '').replace(/\\s*ISK$/i, '');
}}

function clearanceBadge(s) {{
  if (!s) return '<span class="badge b-muted">&mdash;</span>';
  const mm = parseMm(s);
  const cls = mm >= 175 ? 'b-green' : (mm >= 160 ? 'b-amber' : 'b-rose');
  const m = String(s).match(/^([^(]+?)\\s*(\\([^)]+\\))$/);
  if (m) {{
    return `<span class="badge ${{cls}}">${{esc(m[1].trim())}}</span><div class="sub-num">${{esc(m[2])}}</div>`;
  }}
  return `<span class="badge ${{cls}}">${{esc(s)}}</span>`;
}}

function fitBadge(f) {{
  if (!f) return '';
  const low = f.toLowerCase();
  const cls = (low.includes('easy') || low === 'strong' || low === 'good') ? 'b-green' : (low.includes('risky') ? 'b-rose' : 'b-amber');
  return `<span class="badge ${{cls}}">${{esc(f)}}</span>`;
}}

function carplayCell(m) {{
  const s = m.carplay || '';
  const low = s.toLowerCase();
  if (low.includes('no carplay')) {{
    const note = m.carplayNote ? `<div class="sub-num" style="color:var(--amber)">Jan 2027+</div>` : '';
    return `<span class="badge b-red">NO CARPLAY</span>${{note}}`;
  }}
  return `<span class="badge b-blue">${{esc(s.replace('Wireless CarPlay', 'Wireless'))}}</span>`;
}}

function hudBadge(s) {{
  if (!s) return '<span class="badge b-muted">&mdash;</span>';
  const low = s.toLowerCase();
  const m = String(s).match(/^([^(]+?)\\s*(\\([^)]+\\))$/);
  const mainTxt = m ? m[1].trim() : s;
  const subTxt = m ? `<div class="sub-num">${{esc(m[2])}}</div>` : '';
  if (low.includes('no head-up')) return `<span class="badge b-muted">${{esc(mainTxt)}}</span>${{subTxt}}`;
  if (low.includes('optional')) return `<span class="badge">${{esc(mainTxt)}}</span>${{subTxt}}`;
  return `<span class="badge b-green">${{esc(mainTxt)}}</span>${{subTxt}}`;
}}

function syncControls() {{
  localStorage.setItem(LS_LOAN, JSON.stringify(loan));
  document.querySelectorAll('[data-dp]').forEach(b => b.classList.toggle('active', Number(b.dataset.dp) === loan.downPct));
  document.querySelectorAll('[data-term]').forEach(b => b.classList.toggle('active', Number(b.dataset.term) === loan.term));
  document.querySelectorAll('[data-filter]').forEach(b => b.classList.toggle('active', b.dataset.filter === activeFilter));
  document.getElementById('basisBtn').textContent = loanBasis === 'used' ? 'Loan: Avg Used' : 'Loan: New Price';
  const total = DATA.models.length;
  const usedAvail = DATA.models.filter(m => m.usedCount > 0).length;
  document.getElementById('tabAll').textContent = `All Models (${{total}})`;
  document.getElementById('tabUsed').textContent = `Used Live (${{usedAvail}})`;
}}

function getFiltered() {{
  return DATA.models.filter(m => {{
    if (activeFilter === 'used') return m.usedCount > 0;
    if (activeFilter === 'budget') {{
      const p = m.avgUsed ? Math.min(m.avgUsed, m.newPrice || 9e9) : (m.newPrice || 9e9);
      return p <= 6_500_000;
    }}
    if (activeFilter === 'fav') return m.priority <= 4;
    if (activeFilter === 'starred') return starred.has(m.id);
    if (activeFilter === 'carplay') return !(m.carplay || '').toLowerCase().includes('no carplay');
    if (activeFilter === 'hud') return m.hud && !m.hud.toLowerCase().includes('no head-up');
    return true;
  }});
}}

function sortModels(arr) {{
  const copy = [...arr];
  copy.sort((a, b) => {{
    let cmp = 0;
    if (sortKey === 'priority') {{
      const sa = starred.has(a.id) ? 0 : 1, sb = starred.has(b.id) ? 0 : 1;
      cmp = (sa - sb) || (a.priority - b.priority) || ((b.myFitScore || 0) - (a.myFitScore || 0));
    }} else if (sortKey === 'myFit') {{
      cmp = ((b.myFitScore || 0) - (a.myFitScore || 0)) || ((b.overallScore || 0) - (a.overallScore || 0));
    }} else if (sortKey === 'name') {{
      cmp = a.name.localeCompare(b.name);
    }} else if (sortKey === 'newPrice') {{
      cmp = (a.newPrice || 9e9) - (b.newPrice || 9e9);
    }} else if (sortKey === 'avgUsed') {{
      const ua = a.avgUsed || 9e9, ub = b.avgUsed || 9e9;
      cmp = ua - ub;
    }} else if (sortKey === 'loan') {{
      cmp = (effectiveLoanPrice(a) || 9e9) - (effectiveLoanPrice(b) || 9e9);
    }} else if (sortKey === 'range') {{
      cmp = (b.rangeKm || 0) - (a.rangeKm || 0);
    }} else if (sortKey === 'clearance') {{
      cmp = parseMm(b.clearance) - parseMm(a.clearance);
    }} else if (sortKey === 'boot') {{
      cmp = (a.crateFit || '').localeCompare(b.crateFit || '') || (a.boot || '').localeCompare(b.boot || '');
    }} else if (sortKey === 'audio') {{
      cmp = (a.audio || '').localeCompare(b.audio || '');
    }} else if (sortKey === 'carplay') {{
      const ca = (a.carplay || '').toLowerCase().includes('no carplay') ? 1 : 0;
      const cb = (b.carplay || '').toLowerCase().includes('no carplay') ? 1 : 0;
      cmp = ca - cb || a.priority - b.priority;
    }} else if (sortKey === 'hud') {{
      const ha = (a.hud || '').toLowerCase().includes('no head-up') ? 2 : ((a.hud || '').toLowerCase().includes('optional') ? 1 : 0);
      const hb = (b.hud || '').toLowerCase().includes('no head-up') ? 2 : ((b.hud || '').toLowerCase().includes('optional') ? 1 : 0);
      cmp = ha - hb || a.priority - b.priority;
    }}
    return cmp * sortDir;
  }});
  return copy;
}}

const FILTER_TITLES = {{
  all: 'AWD Electric SUV Watchlist — All Models',
  used: 'Models With Used / Demo Listings Live Now',
  budget: 'Budget Models (≤ 6.5M ISK New or Avg Used)',
  fav: 'Your Top Brand Picks (#1 Kia · #2 Škoda · #3 Hyundai · #4 VW)',
  starred: 'Your Starred Model Shortlist',
  carplay: 'Models With Built-In Apple CarPlay',
  hud: 'Models With Head-Up Display (Included or Optional)'
}};

function render() {{
  syncControls();
  const tier = getArionTier(loan.downPct);
  const rows = sortModels(getFiltered());

  document.getElementById('sheetTitle').textContent = `${{FILTER_TITLES[activeFilter] || 'AWD Electric SUV Watchlist'}} (${{rows.length}})`;
  document.getElementById('sheetMeta').innerHTML = `
    <div><strong>Market Data:</strong> ${{esc(DATA.runDate)}} (${{esc(DATA.runTimeUtc.slice(11,16))}} UTC)</div>
    <div><strong>Arion Gr&aelig;nt b&iacute;lal&aacute;n:</strong> ${{loan.downPct}}% down &bull; ${{loan.term}} yr @ ${{tier.ev_rate.toFixed(2)}}% (${{esc(tier.ltv_label)}})</div>
  `;
  document.getElementById('loanColHdr').innerHTML = `Arion<br/>${{loan.downPct}}%/${{loan.term}}y`;
  document.getElementById('sheetFooterRight').textContent = `1 smart row per watched model · Pure Electric AWD · Max ${{DATA.maxAgeMo || 36}} mo (${{DATA.cutoff}}) · ≤ ${{(DATA.maxKm/1000).toFixed(0)}}k km · therealkoalason.github.io/iceland-ev-watch`;

  const withUsed = rows.filter(m => m.usedCount > 0);
  const totalLiveAds = rows.reduce((s, m) => s + m.usedCount, 0);
  const under6 = rows.filter(m => (m.avgUsed && m.avgUsed <= DATA.primaryCap) || (m.newPrice && m.newPrice <= DATA.primaryCap)).length;
  const bestSav = withUsed.reduce((best, m) => (m.avgSavedPct > (best?.avgSavedPct || 0) ? m : best), null);
  const hudIncl = rows.filter(m => m.hud && !m.hud.toLowerCase().includes('no head-up') && !m.hud.toLowerCase().includes('optional')).length;

  document.getElementById('kpiStrip').innerHTML = `
    <div class="kpi-pill"><span>Watched Models:</span> <b>${{rows.length}}</b></div>
    <div class="kpi-pill green"><span>Models &le; 6.0M:</span> <b>${{under6}}</b></div>
    <div class="kpi-pill"><span>Live Used Inventory:</span> <b>${{totalLiveAds}} cars across ${{withUsed.length}} models</b></div>
    <div class="kpi-pill"><span>Biggest Avg Drop:</span> <b>${{bestSav && bestSav.avgSavedPct > 0 ? '-' + Math.round(bestSav.avgSavedPct) + '% (' + esc(bestSav.name.replace(' AWD','')) + ')' : '—'}}</b></div>
    <div class="kpi-pill"><span>Head-Up Display incl. (rec. trim):</span> <b>${{hudIncl}}/${{rows.length}}</b></div>
  `;

  document.querySelectorAll('thead th[data-sort]').forEach(th => {{
    th.classList.toggle('sorted', th.dataset.sort === sortKey);
    th.classList.toggle('asc', th.dataset.sort === sortKey && sortDir === -1);
  }});

  const tbody = document.getElementById('sheetBody');
  if (!rows.length) {{
    tbody.innerHTML = '<tr><td colspan="12" class="empty-row">No models match this filter.</td></tr>';
    return;
  }}

  tbody.innerHTML = rows.map(m => {{
    const isStar = starred.has(m.id);
    const isUnder6 = (m.avgUsed && m.avgUsed <= DATA.primaryCap) || (m.newPrice && m.newPrice <= DATA.primaryCap);
    const rowCls = isUnder6 ? 'primary-row' : (m.priority <= 4 ? 'fav-row' : '');
    const prioCls = m.priority <= 4 ? `prio-${{m.priority}}` : 'prio-other';
    const prioHtml = `<span class="prio-tag ${{prioCls}}">#${{m.priority}}</span>`;

    const trimDetail = [
      m.bestTrim ? `<span class="trim-chip">${{esc(m.bestTrim)}}</span>` : '',
      m.dealer ? esc(m.dealer) : ''
    ].filter(Boolean).join(' · ');

    const newCls = m.newPrice && m.newPrice <= DATA.primaryCap ? 'target' : (m.newPrice > DATA.tentativeCap ? 'over' : '');
    const newCell = m.newPrice
      ? `<div class="price-val ${{newCls}}">${{esc(stripIsk(m.newPriceShort))}}</div>` +
        (m.newPriceHighShort ? `<div class="sub-num">to ${{esc(stripIsk(m.newPriceHighShort))}}</div>` : (m.newOfferCount ? `<div class="sub-num" style="color:var(--emerald)">${{m.newOfferCount}} offer${{m.newOfferCount > 1 ? 's' : ''}}</div>` : ''))
      : '<span class="badge b-muted">&mdash;</span>';

    let usedCell = '';
    if (m.usedCount > 0) {{
      const uCls = m.avgUsed <= DATA.primaryCap ? 'target' : '';
      const savTag = m.avgSavedPct > 0 ? ` <span class="badge b-green">-${{Math.round(m.avgSavedPct)}}%</span>` : '';
      const lowTxt = m.usedCount > 1 ? ` · ${{esc(stripIsk(m.minUsedShort))}}` : '';
      const linkPart = m.bestUrl
        ? `<a class="live-link" href="${{esc(m.bestUrl)}}" target="_blank" rel="noopener noreferrer">${{m.usedCount}} live${{lowTxt}} &rarr;</a>`
        : `${{m.usedCount}} live${{lowTxt}}`;
      usedCell = `<div class="price-val ${{uCls}}">${{esc(stripIsk(m.avgUsedShort))}}${{savTag}}</div><div class="sub-num">${{linkPart}}</div>`;
    }} else {{
      const newLink = m.bestUrl
        ? `<a class="live-link" href="${{esc(m.bestUrl)}}" target="_blank" rel="noopener noreferrer">New offer &rarr;</a>`
        : 'Watchlist';
      usedCell = `<span class="badge b-muted">No used</span><div class="sub-num">${{newLink}}</div>`;
    }}

    const lp = effectiveLoanPrice(m);
    const mo = calcMonthly(lp);
    const basisTag = (loanBasis === 'used' && m.avgUsed) ? 'used' : 'new';
    const loanCell = lp
      ? `<div class="price-val">${{fmtMoK(mo)}}</div><div class="sub-num">${{fmtDownM(lp)}} (${{basisTag}})</div>`
      : '<span class="badge b-muted">&mdash;</span>';

    const rCls = m.rangeKm >= 540 ? 'range-hi' : (m.rangeKm >= 480 ? 'range-mid' : 'range-lo');
    const rangeCell = m.rangeKm ? `<span class="range-val ${{rCls}}">${{m.rangeKm}} km</span>` : '—';

    const fitCls = m.myFitScore >= 84 ? 'b-green' : (m.myFitScore >= 78 ? 'b-blue' : 'b-rose');
    const fitCell = m.myFitScore
      ? `<span class="badge ${{fitCls}}" style="font-size:10px;padding:1.5px 6px">${{m.myFitScore}}</span><div class="sub-num">all ${{m.overallScore || '—'}}</div>`
      : '<span class="badge b-muted">&mdash;</span>';

    return `
      <tr class="${{rowCls}}">
        <td class="ctr" style="white-space:nowrap">
          <button type="button" class="star-btn ${{isStar ? 'on' : ''}}" data-star="${{esc(m.id)}}" title="Star model">&#9733;</button>${{prioHtml}}
        </td>
        <td>
          <div class="model-name">${{esc(m.name)}}</div>
          <div class="trim-line" title="${{esc((m.bestTrim || '') + (m.trimsNote ? ' — ' + m.trimsNote : ''))}}">${{trimDetail}}</div>
        </td>
        <td class="ctr">${{fitCell}}</td>
        <td class="num">${{newCell}}</td>
        <td class="num">${{usedCell}}</td>
        <td class="num">${{loanCell}}</td>
        <td class="num">${{rangeCell}}</td>
        <td class="ctr">${{clearanceBadge(m.clearance)}}</td>
        <td>
          <div>${{esc(m.boot || '—')}}</div>
          <div class="sub-badge">${{fitBadge(m.crateFit)}}</div>
        </td>
        <td class="spk-cell">${{esc(m.audio || '—')}}</td>
        <td class="ctr">${{carplayCell(m)}}</td>
        <td class="ctr">${{hudBadge(m.hud)}}</td>
      </tr>
    `;
  }}).join('');
}}

document.querySelectorAll('[data-filter]').forEach(btn => {{
  btn.addEventListener('click', () => {{
    activeFilter = btn.dataset.filter;
    render();
  }});
}});

document.querySelectorAll('[data-dp]').forEach(btn => {{
  btn.addEventListener('click', () => {{
    loan.downPct = Number(btn.dataset.dp);
    render();
  }});
}});

document.querySelectorAll('[data-term]').forEach(btn => {{
  btn.addEventListener('click', () => {{
    loan.term = Number(btn.dataset.term);
    render();
  }});
}});

document.getElementById('basisBtn').addEventListener('click', () => {{
  loanBasis = loanBasis === 'used' ? 'new' : 'used';
  render();
}});

document.querySelectorAll('thead th[data-sort]').forEach(th => {{
  th.addEventListener('click', () => {{
    const k = th.dataset.sort;
    if (sortKey === k) sortDir *= -1;
    else {{ sortKey = k; sortDir = 1; }}
    render();
  }});
}});

document.getElementById('sheetBody').addEventListener('click', e => {{
  const btn = e.target.closest('[data-star]');
  if (!btn) return;
  const id = btn.dataset.star;
  if (starred.has(id)) starred.delete(id); else starred.add(id);
  localStorage.setItem(LS_MSTAR, JSON.stringify([...starred]));
  render();
}});

const themeBtn = document.getElementById('themeBtn');
if (localStorage.getItem(LS_LIGHT) === '1') {{
  document.body.classList.add('light');
  themeBtn.textContent = 'Dark Mode';
}}
themeBtn.addEventListener('click', () => {{
  const isLight = document.body.classList.toggle('light');
  localStorage.setItem(LS_LIGHT, isLight ? '1' : '0');
  themeBtn.textContent = isLight ? 'Dark Mode' : 'Light Mode';
}});

document.getElementById('printBtn').addEventListener('click', () => window.print());

render();
</script>
</body>
</html>
"""


# ---------------------------------------------------------------------------
# Visual PNG Preview Card Renderer (for ntfy banner preview)
# ---------------------------------------------------------------------------

def find_browser_exe() -> str | None:
    candidates = [
        r"C:\Program Files (x86)\Microsoft\Edge\Application\msedge.exe",
        r"C:\Program Files\Microsoft\Edge\Application\msedge.exe",
        r"C:\Program Files\Google\Chrome\Application\chrome.exe",
        r"C:\Program Files (x86)\Google\Chrome\Application\chrome.exe",
        "/usr/bin/google-chrome",
        "/usr/bin/chromium",
        "/usr/bin/chromium-browser",
    ]
    for path in candidates:
        if os.path.exists(path):
            return path
    return shutil.which("msedge") or shutil.which("google-chrome") or shutil.which("chromium")


def build_preview_card_html(
    listings: list[Listing],
    diff: dict[str, Any],
    history: dict[str, dict[str, Any]],
    benchmarks: dict[str, int],
    thumb_map: dict[str, str],
    cfg: dict[str, Any],
    run_date: str,
) -> tuple[str, int]:
    meta_by_model = model_meta_map(cfg)
    used_p = sort_by_priority([x for x in listings if x.category == "used_demo" and x.tier == "primary"], cfg)
    used_t = sort_by_priority([x for x in listings if x.category == "used_demo" and x.tier == "tentative"], cfg)
    new_offers_all = [x for x in listings if x.category == "new_offer"]
    new_favs = sorted([x for x in new_offers_all if model_priority(x.model_group, cfg) <= 3], key=lambda x: (model_priority(x.model_group, cfg), x.price_isk))
    new_other = sorted([x for x in new_offers_all if model_priority(x.model_group, cfg) > 3], key=lambda x: x.price_isk)
    new_offers = new_favs + new_other

    primary_cap = cfg["primary_max_price_isk"]
    tentative_cap = cfg["tentative_max_price_isk"]
    cut_y, cut_m = rolling_cutoff(cfg["max_age_months"])

    img_cache: dict[str, str] = {}
    used_shown = (used_p + used_t)[:5]
    new_shown = new_offers[:4]
    for item in used_shown + new_shown:
        if item.uid not in img_cache:
            fb = meta_by_model.get(item.model_group, {}).get("fallback_image", "")
            rel = thumb_map.get(item.uid)
            local_p = (DOCS_DIR / rel) if rel else None
            img_cache[item.uid] = fetch_image_data_uri(item.image_url, fb, local_thumb=local_p)

    new_cnt = len(diff["new_items"])
    drop_cnt = sum(1 for c in diff["price_changes"] if c["delta"] < 0)
    rem_cnt = len(diff["removed_items"])
    has_changes = bool(new_cnt or len(diff["price_changes"]) or rem_cnt)

    def esc(s: str) -> str:
        return html.escape(str(s), quote=True)

    change_rows = 1
    if diff["is_first_run"]:
        changes_html = '<div class="banner info"><span class="dot cyan"></span><div><strong>Baseline Ready</strong> — Daily diffs start tomorrow at 08:00.</div></div>'
    elif has_changes:
        pills = []
        change_rows = 0
        for it in diff["new_items"][:3]:
            cls = "emerald" if it.tier == "primary" else "amber"
            pills.append(f'<div class="chg-row"><span class="tag {cls}">NEW</span><span class="chg-title">{esc(it.title)}</span><span class="chg-val">{esc(fmt_isk_short(it.price_isk))}</span></div>')
            change_rows += 1
        for ch in diff["price_changes"][:3]:
            it = ch["item"]
            cls = "emerald" if ch["delta"] < 0 else "rose"
            pills.append(f'<div class="chg-row"><span class="tag {cls}">{ch["delta"] // 1000:+d}k</span><span class="chg-title">{esc(it.title)}</span><span class="chg-val">{esc(fmt_isk_short(ch["new_price"]))}</span></div>')
            change_rows += 1
        for old in diff["removed_items"][:2]:
            pills.append(f'<div class="chg-row"><span class="tag rose">SOLD</span><span class="chg-title sold">{esc(old["title"])}</span><span class="chg-val">{esc(fmt_isk_short(int(old["price_isk"])))}</span></div>')
            change_rows += 1
        changes_html = f'<div class="banner active">{"".join(pills)}</div>'
    else:
        changes_html = '<div class="banner calm"><span class="dot slate"></span><div><strong>No changes since yesterday</strong> — tap notification to open interactive EV Watch app.</div></div>'

    used_cards_html: list[str] = []
    if not used_shown:
        used_cards_html.append('<div class="empty">No used or demo AWD EVs currently match under 8.5M ISK.</div>')
    else:
        for it in used_shown:
            is_primary = it.tier == "primary"
            tier_cls = "primary" if is_primary else "tentative"
            tier_lbl = "TARGET <=6M" if is_primary else "TENTATIVE"
            pct = min(100.0, max(6.0, (it.price_isk / tentative_cap) * 100.0))
            target_mark = (primary_cap / tentative_cap) * 100.0
            meta = meta_by_model.get(it.model_group, {})
            sav = compute_savings(it, benchmarks, cfg)
            hm = listing_history_metrics(it.uid, it.price_isk, history, run_date)

            sav_cls = "good" if sav["saved_pct"] >= 10 else ("mid" if sav["saved_pct"] > 0 else "warn")
            deal_tags = []
            if sav["label"]:
                deal_tags.append(f'<span class="deal {sav_cls}">{esc(sav["label"])}</span>')
            if hm["days_on_market"] > 0:
                deal_tags.append(f'<span class="deal dom">{hm["days_on_market"]}d on market</span>')

            badges = [
                f'<span class="spec">Clearance: {esc(meta["clearance"])}</span>' if meta.get("clearance") else "",
                f'<span class="spec">Boot: {esc(meta["boot"])}</span>' if meta.get("boot") else "",
                f'<span class="spec">Audio: {esc(meta["audio"])}</span>' if meta.get("audio") else "",
            ]
            img_src = img_cache.get(it.uid, "")
            img_tag = f'<img src="{img_src}" />' if img_src else '<div class="no-img">EV</div>'
            dealer_short = it.dealer[:26] + ("..." if len(it.dealer) > 26 else "")
            prio_num = model_priority(it.model_group, cfg)
            prio_lbl = meta.get("priority_label") or "UNTESTED"
            prio_cls = f"p{prio_num}" if prio_num <= 3 else "p-other"
            used_cards_html.append(f"""
            <div class="car-card {tier_cls}">
              <div class="car-thumb">{img_tag}<span class="tier-pill {tier_cls}">{tier_lbl}</span><span class="prio-pill {prio_cls}">{esc(prio_lbl)}</span></div>
              <div class="car-body">
                <div class="car-top">
                  <div class="car-title">{esc(it.title)}</div>
                  <div class="car-price {tier_cls}">{esc(fmt_isk_short(it.price_isk))}</div>
                </div>
                <div class="car-meta">
                  <span>{esc(fmt_km_short(it.mileage_km))}</span><span>&bull;</span><span>{esc(dealer_short)}</span>
                </div>
                {f'<div class="deals">{"".join(deal_tags)}</div>' if deal_tags else ''}
                <div class="bar-wrap">
                  <div class="bar-track">
                    <div class="bar-fill {tier_cls}" style="width:{pct:.1f}%"></div>
                    <div class="bar-marker" style="left:{target_mark:.1f}%"></div>
                  </div>
                  <div class="bar-labels"><span>0</span><span class="bar-target-lbl" style="left:{target_mark:.1f}%">6M target</span><span>8.5M</span></div>
                </div>
                <div class="specs">{"".join(b for b in badges if b)}</div>
              </div>
            </div>""")

    new_cards_html: list[str] = []
    for it in new_shown:
        img_src = img_cache.get(it.uid, "")
        img_tag = f'<img src="{img_src}" />' if img_src else '<div class="no-img">EV</div>'
        short_name = it.model_group.replace(" Dual Motor", "").replace(" e-4ORCE", "").replace(" AWD", "")
        grant_pill = '<span class="grant-pill">EV GRANT</span>' if "grant" in it.extra.lower() else ""
        range_match = re.search(r"(\d+\s*km\s*WLTP)", it.extra)
        rng = range_match.group(1) if range_match else it.extra
        n_meta = meta_by_model.get(it.model_group, {})
        n_prio = model_priority(it.model_group, cfg)
        n_prio_pill = f'<span class="new-prio p{n_prio}">{esc(n_meta.get("priority_label", ""))}</span>' if n_prio <= 3 else ""
        new_cards_html.append(f"""
        <div class="new-card">
          <div class="new-thumb">{img_tag}{n_prio_pill}{grant_pill}</div>
          <div class="new-info">
            <div class="new-name">{esc(short_name)}</div>
            <div class="new-price">{esc(fmt_isk_short(it.price_isk))}</div>
            <div class="new-sub">{esc(rng)}</div>
          </div>
        </div>""")

    used_count = max(1, len(used_shown))
    new_rows = (len(new_shown) + 1) // 2 if new_shown else 0
    est_height = 190 + (change_rows * 32 + 28) + (used_count * 144 + 40) + (new_rows * 90 + 48 if new_rows else 0) + 36
    change_kpi = f"+{new_cnt} / -{rem_cnt}" if not diff["is_first_run"] else "BASE"
    change_kpi_cls = "emerald" if (new_cnt > 0 or drop_cnt > 0) else ("rose" if rem_cnt > 0 else "muted")

    doc = f"""<!DOCTYPE html>
<html lang="en"><head><meta charset="utf-8" />
<style>
  * {{ box-sizing: border-box; margin: 0; padding: 0; }}
  body {{ font-family: 'Segoe UI', -apple-system, Roboto, sans-serif; background: linear-gradient(160deg, #0b1120 0%, #111827 55%, #0f172a 100%); color: #f8fafc; width: 680px; padding: 20px; }}
  .header {{ display: flex; justify-content: space-between; align-items: flex-start; margin-bottom: 14px; }}
  .brand {{ font-size: 11px; font-weight: 700; letter-spacing: 1.6px; color: #38bdf8; text-transform: uppercase; }}
  .h1 {{ font-size: 23px; font-weight: 800; margin-top: 2px; }}
  .header-right {{ display: flex; align-items: center; gap: 6px; }}
  .cmp-link {{
    background: rgba(52, 211, 153, 0.14); border: 1px solid rgba(52, 211, 153, 0.4);
    color: #6ee7b7; font-size: 12px; font-weight: 700; padding: 5px 11px; border-radius: 999px; white-space: nowrap;
  }}
  .date-pill {{ background: rgba(56,189,248,0.14); border: 1px solid rgba(56,189,248,0.35); color: #7dd3fc; font-size: 12px; font-weight: 700; padding: 5px 11px; border-radius: 999px; }}
  .filters {{ font-size: 11.5px; color: #94a3b8; margin-bottom: 14px; }}
  .kpis {{ display: grid; grid-template-columns: repeat(4, 1fr); gap: 10px; margin-bottom: 14px; }}
  .kpi {{ background: rgba(30,41,59,0.78); border: 1px solid rgba(148,163,184,0.16); border-radius: 12px; padding: 10px 12px; }}
  .kpi.glow-emerald {{ border-color: rgba(16,185,129,0.55); background: rgba(6,78,59,0.35); }}
  .kpi-num {{ font-size: 22px; font-weight: 800; line-height: 1.1; }}
  .kpi-num.emerald {{ color: #34d399; }} .kpi-num.amber {{ color: #fbbf24; }} .kpi-num.cyan {{ color: #38bdf8; }} .kpi-num.rose {{ color: #fb7185; }} .kpi-num.muted {{ color: #cbd5e1; font-size: 18px; padding-top: 3px; }}
  .kpi-lbl {{ font-size: 10.5px; font-weight: 600; color: #94a3b8; margin-top: 3px; text-transform: uppercase; }}
  .banner {{ border-radius: 12px; padding: 10px 14px; margin-bottom: 16px; font-size: 12.5px; display: flex; flex-direction: column; gap: 6px; }}
  .banner.info, .banner.calm {{ flex-direction: row; align-items: center; gap: 10px; background: rgba(30,41,59,0.7); border: 1px solid rgba(148,163,184,0.18); color: #cbd5e1; }}
  .banner.active {{ background: rgba(15,23,42,0.9); border: 1px solid rgba(52,211,153,0.45); }}
  .dot {{ width: 9px; height: 9px; border-radius: 50%; flex-shrink: 0; }} .dot.cyan {{ background: #38bdf8; }} .dot.slate {{ background: #64748b; }}
  .chg-row {{ display: flex; align-items: center; gap: 8px; }} .chg-title {{ flex: 1; font-weight: 600; white-space: nowrap; overflow: hidden; text-overflow: ellipsis; }} .chg-title.sold {{ text-decoration: line-through; color: #94a3b8; }} .chg-val {{ font-weight: 700; }}
  .tag {{ font-size: 10px; font-weight: 800; padding: 2px 7px; border-radius: 5px; }} .tag.emerald {{ background: #059669; color: #ecfdf5; }} .tag.amber {{ background: #d97706; color: #fffbeb; }} .tag.rose {{ background: #e11d48; color: #fff1f2; }}
  .sec-title {{ font-size: 11.5px; font-weight: 800; letter-spacing: 1px; text-transform: uppercase; color: #94a3b8; margin: 14px 0 9px; display: flex; justify-content: space-between; }}
  .car-list {{ display: flex; flex-direction: column; gap: 10px; }}
  .car-card {{ display: flex; gap: 12px; padding: 10px; background: rgba(30,41,59,0.78); border-radius: 14px; border: 1px solid rgba(148,163,184,0.16); }}
  .car-card.primary {{ border-color: rgba(52,211,153,0.55); background: linear-gradient(135deg, rgba(6,78,59,0.42), rgba(30,41,59,0.85)); }}
  .car-thumb {{ position: relative; width: 150px; height: 114px; flex-shrink: 0; border-radius: 10px; overflow: hidden; background: #1e293b; }}
  .car-thumb img {{ width: 100%; height: 100%; object-fit: cover; display: block; }}
  .no-img {{ width: 100%; height: 100%; display: flex; align-items: center; justify-content: center; font-weight: 800; color: #475569; }}
  .tier-pill {{ position: absolute; top: 6px; left: 6px; font-size: 9px; font-weight: 800; padding: 2px 6px; border-radius: 5px; }}
  .tier-pill.primary {{ background: #10b981; color: #022c22; }} .tier-pill.tentative {{ background: rgba(15,23,42,0.82); color: #fbbf24; border: 1px solid rgba(251,191,36,0.45); }}
  .prio-pill {{ position: absolute; bottom: 6px; left: 6px; font-size: 9px; font-weight: 800; padding: 2px 6px; border-radius: 5px; }}
  .new-prio {{ position: absolute; top: 4px; left: 4px; font-size: 8.5px; font-weight: 800; padding: 1px 5px; border-radius: 4px; }}
  .p1 {{ background: #f59e0b; color: #1c1917; }} .p2 {{ background: #38bdf8; color: #082f49; }} .p3 {{ background: #a78bfa; color: #1e1b4b; }} .p-other {{ background: rgba(15,23,42,0.78); color: #94a3b8; border: 1px solid rgba(148,163,184,0.3); }}
  .car-body {{ flex: 1; min-width: 0; display: flex; flex-direction: column; justify-content: space-between; }}
  .car-top {{ display: flex; justify-content: space-between; align-items: flex-start; gap: 8px; }}
  .car-title {{ font-size: 14px; font-weight: 700; line-height: 1.2; }}
  .car-price {{ font-size: 15px; font-weight: 800; white-space: nowrap; }} .car-price.primary {{ color: #34d399; }} .car-price.tentative {{ color: #fbbf24; }}
  .car-meta {{ font-size: 11.5px; color: #94a3b8; display: flex; gap: 5px; margin-top: 2px; }}
  .deals {{ display: flex; flex-wrap: wrap; gap: 5px; margin-top: 4px; }}
  .deal {{ font-size: 10px; font-weight: 700; padding: 2px 6px; border-radius: 5px; }}
  .deal.good {{ background: rgba(16,185,129,0.2); color: #34d399; border: 1px solid rgba(52,211,153,0.35); }}
  .deal.mid {{ background: rgba(56,189,248,0.15); color: #7dd3fc; border: 1px solid rgba(56,189,248,0.3); }}
  .deal.warn {{ background: rgba(244,63,94,0.16); color: #fda4af; border: 1px solid rgba(251,113,133,0.35); }}
  .deal.dom {{ background: rgba(245,158,11,0.14); color: #fcd34d; border: 1px solid rgba(251,191,36,0.3); }}
  .bar-wrap {{ margin: 5px 0 3px; }} .bar-track {{ position: relative; height: 6px; background: rgba(15,23,42,0.85); border-radius: 999px; }}
  .bar-fill {{ height: 100%; border-radius: 999px; }} .bar-fill.primary {{ background: linear-gradient(90deg, #10b981, #34d399); }} .bar-fill.tentative {{ background: linear-gradient(90deg, #38bdf8, #fbbf24); }}
  .bar-marker {{ position: absolute; top: -2px; width: 2px; height: 10px; background: #34d399; border-radius: 2px; }}
  .bar-labels {{ position: relative; display: flex; justify-content: space-between; font-size: 9px; color: #64748b; margin-top: 2px; }}
  .bar-target-lbl {{ position: absolute; transform: translateX(-50%); color: #34d399; font-weight: 700; }}
  .specs {{ display: flex; flex-wrap: wrap; gap: 5px; margin-top: 2px; }}
  .spec {{ font-size: 10px; font-weight: 600; color: #cbd5e1; background: rgba(15,23,42,0.65); border: 1px solid rgba(148,163,184,0.18); padding: 2px 6px; border-radius: 5px; }}
  .new-grid {{ display: grid; grid-template-columns: repeat(2, 1fr); gap: 9px; }}
  .new-card {{ display: flex; gap: 9px; padding: 8px; background: rgba(30,41,59,0.62); border: 1px solid rgba(148,163,184,0.14); border-radius: 12px; align-items: center; }}
  .new-thumb {{ position: relative; width: 92px; height: 64px; flex-shrink: 0; border-radius: 8px; overflow: hidden; background: #1e293b; }}
  .new-thumb img {{ width: 100%; height: 100%; object-fit: cover; display: block; }}
  .grant-pill {{ position: absolute; bottom: 4px; left: 4px; background: rgba(14,165,233,0.92); color: #082f49; font-size: 8.5px; font-weight: 800; padding: 1px 5px; border-radius: 4px; }}
  .new-info {{ min-width: 0; }} .new-name {{ font-size: 12.5px; font-weight: 700; white-space: nowrap; overflow: hidden; text-overflow: ellipsis; }} .new-price {{ font-size: 13.5px; font-weight: 800; color: #38bdf8; margin-top: 1px; }} .new-sub {{ font-size: 10.5px; color: #94a3b8; margin-top: 2px; }}
  .empty {{ padding: 16px; text-align: center; color: #94a3b8; background: rgba(30,41,59,0.5); border-radius: 12px; font-size: 13px; }}
  .footer {{ margin-top: 14px; font-size: 10.5px; color: #64748b; display: flex; justify-content: space-between; }}
</style></head><body>
  <div class="header"><div><div class="brand">Iceland EV Market Radar</div><div class="h1">AWD Electric SUV Watch</div></div><div class="date-pill">{esc(run_date)}</div></div>
  <div class="filters">Pure Electric &bull; AWD &bull; Max {cfg["max_age_months"]} mo ({cut_y}-{cut_m:02d}+) &bull; &le; {esc(fmt_km_short(cfg["max_mileage_km"]))} &bull; Target &le; 6.0M ISK (Tentative &le; 8.5M)</div>
  <div class="kpis">
    <div class="kpi {'glow-emerald' if used_p else ''}"><div class="kpi-num emerald">{len(used_p)}</div><div class="kpi-lbl">Target &le; 6M</div></div>
    <div class="kpi"><div class="kpi-num amber">{len(used_t)}</div><div class="kpi-lbl">Used 6–8.5M</div></div>
    <div class="kpi"><div class="kpi-num cyan">{len(new_offers)}</div><div class="kpi-lbl">New Offers</div></div>
    <div class="kpi"><div class="kpi-num {change_kpi_cls}">{esc(change_kpi)}</div><div class="kpi-lbl">Daily Diff</div></div>
  </div>
  {changes_html}
  <div class="sec-title"><span>Used &amp; Demo AWD ({len(used_p) + len(used_t)}) &mdash; Sorted by Priority</span><span>#1 EV5 &bull; #2 Ioniq 5 &bull; #3 ID.4</span></div>
  <div class="car-list">{"".join(used_cards_html)}</div>
  {f'<div class="sec-title"><span>Top Picks &amp; Cheapest New Dealer Offers ({len(new_offers)} total)</span><span>veldurafbil.is</span></div><div class="new-grid">{"".join(new_cards_html)}</div>' if new_cards_html else ''}
  <div class="footer"><span>Tap notification to open live interactive web dashboard</span><span>2-crate: 102&times;67.5&times;47 cm</span></div>
</body></html>"""
    return doc, est_height


def render_png_card(html_path: Path, png_path: Path, height_px: int) -> bool:
    browser = find_browser_exe()
    if not browser:
        print("[WARN] Headless browser not found; skipping PNG card render.", file=sys.stderr)
        return False
    cmd = [
        browser,
        "--headless=new",
        "--no-sandbox",
        "--disable-gpu",
        "--hide-scrollbars",
        "--force-device-scale-factor=2",
        f"--window-size=680,{height_px}",
        f"--screenshot={png_path}",
        html_path.resolve().as_uri(),
    ]
    res = subprocess.run(cmd, capture_output=True, text=True, timeout=30)
    ok = res.returncode == 0 and png_path.exists() and png_path.stat().st_size > 5000
    if not ok:
        print(f"[WARN] PNG render failed (rc={res.returncode}): {res.stderr[:200]}", file=sys.stderr)
    return ok


# ---------------------------------------------------------------------------
# Markdown Report & Clean ntfy Push Notifications
# ---------------------------------------------------------------------------

def build_markdown_report(
    listings: list[Listing],
    diff: dict[str, Any],
    history: dict[str, dict[str, Any]],
    benchmarks: dict[str, int],
    errors: list[str],
    cfg: dict[str, Any],
    run_date: str,
) -> str:
    cut_y, cut_m = rolling_cutoff(cfg["max_age_months"])
    lines: list[str] = [
        f"# Iceland AWD EV Daily Report — {run_date}",
        "",
        (
            f"**Filters:** Pure Electric · AWD · Max {cfg['max_age_months']} months old "
            f"(cutoff {cut_y}-{cut_m:02d}+) · ≤ {fmt_km(cfg['max_mileage_km'])} · "
            f"Primary ≤ {fmt_isk(cfg['primary_max_price_isk'])} · "
            f"Tentative ≤ {fmt_isk(cfg['tentative_max_price_isk'])}"
        ),
        "",
    ]
    lines.append("## Changes Since Last Run")
    if diff["is_first_run"]:
        lines.append("- *First baseline run.*")
    else:
        has_any = False
        for item in diff["new_items"]:
            has_any = True
            lines.append(f"- **NEW:** [{item.title}]({item.url}) — **{fmt_isk(item.price_isk)}** · {fmt_km(item.mileage_km)} · {item.dealer}")
        for ch in diff["price_changes"]:
            has_any = True
            item = ch["item"]
            lines.append(f"- **PRICE:** [{item.title}]({item.url}): {fmt_isk(ch['old_price'])} -> **{fmt_isk(ch['new_price'])}**")
        for old in diff["removed_items"]:
            has_any = True
            lines.append(f"- **SOLD/REMOVED:** ~~{old['title']}~~ — {fmt_isk(old['price_isk'])}")
        if not has_any:
            lines.append("- No changes since the previous run.")
    lines.append("")

    def render_section(heading: str, items: list[Listing], show_savings: bool) -> None:
        lines.append(f"## {heading} ({len(items)})")
        if not items:
            lines.append("_None currently matching._\n")
            return
        if show_savings:
            lines.append("| Model | Listing | Price | vs New | Market Age | Mileage | Dealer |")
            lines.append("| :--- | :--- | ---: | :--- | ---: | ---: | :--- |")
        else:
            lines.append("| Model | Listing | Price | Mileage | Dealer | Specs |")
            lines.append("| :--- | :--- | ---: | ---: | :--- | :--- |")
        for it in sort_by_priority(items, cfg):
            if show_savings:
                sav = compute_savings(it, benchmarks, cfg)
                hm = listing_history_metrics(it.uid, it.price_isk, history, run_date)
                dom = f"{hm['days_on_market']}d" if hm["days_on_market"] > 0 else "New"
                lines.append(
                    f"| {it.model_group} | [{it.title}]({it.url}) | {fmt_isk(it.price_isk)} | "
                    f"{sav['label'] or '-'} | {dom} | {fmt_km(it.mileage_km)} | {it.dealer} |"
                )
            else:
                notes = " · ".join(x for x in [it.listed_info, it.extra] if x)
                lines.append(
                    f"| {it.model_group} | [{it.title}]({it.url}) | {fmt_isk(it.price_isk)} | "
                    f"{fmt_km(it.mileage_km)} | {it.dealer} | {notes} |"
                )
        lines.append("")

    render_section("Used / Demo — Primary Target (<= 6.0M ISK)", [x for x in listings if x.category == "used_demo" and x.tier == "primary"], True)
    render_section("Used / Demo — Tentative (6.0M - 8.5M ISK)", [x for x in listings if x.category == "used_demo" and x.tier == "tentative"], True)
    render_section("New Dealer Offers — Primary Target (<= 6.0M ISK)", [x for x in listings if x.category == "new_offer" and x.tier == "primary"], False)
    render_section("New Dealer Offers — Tentative (6.0M - 8.5M ISK)", [x for x in listings if x.category == "new_offer" and x.tier == "tentative"], False)

    if errors:
        lines.append("## Source Warnings")
        for err in errors:
            lines.append(f"- `{err}`")
        lines.append("")

    return "\n".join(lines)


def ascii_header(value: str) -> str:
    return value.replace("\r", " ").replace("\n", " ").encode("ascii", "replace").decode("ascii")


def send_ntfy_notification(
    cfg: dict[str, Any],
    png_path: Path | None,
    listings: list[Listing],
    diff: dict[str, Any],
    benchmarks: dict[str, int],
    run_date: str,
) -> None:
    ntfy_cfg = cfg.get("ntfy", {})
    topic = (os.environ.get("NTFY_TOPIC") or ntfy_cfg.get("topic") or "").strip()
    if not topic:
        print("[WARN] NTFY_TOPIC not set; skipping push notification.", file=sys.stderr)
        return
    server = ntfy_cfg.get("server", "https://ntfy.sh").rstrip("/")
    dashboard_url = (os.environ.get("DASHBOARD_URL") or cfg.get("dashboard_url") or "").strip()
    url = f"{server}/{urllib.parse.quote(topic)}"

    used_p = sort_by_priority([x for x in listings if x.category == "used_demo" and x.tier == "primary"], cfg)
    used_t = sort_by_priority([x for x in listings if x.category == "used_demo" and x.tier == "tentative"], cfg)
    new_cnt = len(diff["new_items"])
    drop_cnt = sum(1 for c in diff["price_changes"] if c["delta"] < 0)
    rise_cnt = sum(1 for c in diff["price_changes"] if c["delta"] > 0)
    rem_cnt = len(diff["removed_items"])

    hot_primary = any(x.tier == "primary" for x in diff["new_items"]) or any(
        c["item"].tier == "primary" and c["delta"] < 0 for c in diff["price_changes"]
    )
    priority = "high" if hot_primary else "default"

    if new_cnt or drop_cnt or rise_cnt or rem_cnt:
        parts = []
        if new_cnt:
            parts.append(f"+{new_cnt} new")
        if drop_cnt:
            parts.append(f"{drop_cnt} drop{'s' if drop_cnt != 1 else ''}")
        if rise_cnt:
            parts.append(f"{rise_cnt} price up")
        if rem_cnt:
            parts.append(f"-{rem_cnt} sold")
        title = f"EV Watch ({run_date}): {', '.join(parts)}"
    else:
        title = f"EV Watch ({run_date}): No changes today"

    actions: list[str] = []
    if dashboard_url:
        base_dash = dashboard_url.rstrip("/") + "/"
        actions.append(f"view, Live Listings, {base_dash}")
        actions.append(f"view, A4 Sheet, {base_dash}sheet.html")
        actions.append(f"view, Compare Chart, {base_dash}compare.html")

    ranked_used = sort_by_priority(diff["new_items"], cfg) + used_p + used_t
    seen_btn: set[str] = set()
    for it in ranked_used:
        if len(actions) >= 3:
            break
        if it.url in seen_btn or it.category != "used_demo":
            continue
        seen_btn.add(it.url)
        short = (
            it.model_group.replace(" Dual Motor", "")
            .replace(" e-4ORCE", "")
            .replace(" Pro 4MOTION", "")
            .replace(" AWD", "")
            .replace("Hyundai ", "")
            .replace("Peugeot ", "")
            .replace("Ford ", "")
        )
        label = f"{short} {it.price_isk / 1_000_000:.2f}M".replace(",", "")
        actions.append(f"view, {label}, {it.url}")

    top_item = (used_p + used_t)[0] if (used_p or used_t) else None
    change_bits: list[str] = []
    for it in sort_by_priority(diff["new_items"], cfg)[:2]:
        change_bits.append(f"NEW: {it.model_group.replace(' AWD', '')} {fmt_isk_short(it.price_isk)}")
    for ch in [c for c in diff["price_changes"] if c["delta"] < 0][:2]:
        it = ch["item"]
        drop_k = abs(round(ch["delta"] / 1000))
        change_bits.append(f"DROP: {it.model_group.replace(' AWD', '')} -{drop_k}k ({fmt_isk_short(it.price_isk)})")
    for rem in diff["removed_items"][:2]:
        rem_name = str(rem.get("model_group") or rem.get("title") or "Car").replace(" AWD", "")
        change_bits.append(f"SOLD: {rem_name}")

    if change_bits:
        summary_msg = " | ".join(change_bits[:3]) + f" | {len(used_p)} <=6M, {len(used_t)} tent."
    elif top_item:
        sav = compute_savings(top_item, benchmarks, cfg)
        sav_txt = f" (-{round(sav['saved_pct'])}% vs new)" if sav["saved_pct"] > 0 else ""
        top_short = top_item.model_group.replace(" AWD", "")
        summary_msg = f"No changes (0 new, 0 drops, 0 sold) | Top: {top_short} {fmt_isk_short(top_item.price_isk)}{sav_txt} | {len(used_p)} <=6M, {len(used_t)} tent."
    else:
        summary_msg = f"No changes | 0 used matches | {sum(1 for x in listings if x.category == 'new_offer')} new offers"

    headers = {
        "Title": ascii_header(title),
        "Priority": priority,
        "Tags": "car,zap",
    }
    if dashboard_url:
        headers["Click"] = dashboard_url
    if actions:
        headers["Actions"] = "; ".join(ascii_header(a) for a in actions)

    if png_path and png_path.exists() and ntfy_cfg.get("visual_card", True):
        png_bytes = png_path.read_bytes()
        put_headers = dict(headers)
        put_headers["Message"] = ascii_header(summary_msg)
        put_headers["Filename"] = f"iceland-ev-{run_date}.png"
        for attempt in range(3):
            try:
                req = urllib.request.Request(url, data=png_bytes, method="PUT", headers=put_headers)
                with urllib.request.urlopen(req, timeout=25) as resp:
                    print(f"[OK] Sent visual PNG push to {url} ({len(png_bytes)} bytes, HTTP {resp.status})")
                    return
            except Exception as e:
                print(f"[WARN] ntfy PNG upload attempt {attempt + 1} failed: {e}", file=sys.stderr)
                time.sleep(2 * (attempt + 1))
        print("[WARN] Falling back to lightweight text+buttons ntfy push...", file=sys.stderr)

    for attempt in range(3):
        try:
            req = urllib.request.Request(url, data=summary_msg.encode("utf-8"), method="POST", headers=headers)
            with urllib.request.urlopen(req, timeout=15) as resp:
                print(f"[OK] Sent clean push to {url} (HTTP {resp.status})")
                return
        except Exception as e:
            print(f"[WARN] ntfy POST attempt {attempt + 1} failed: {e}", file=sys.stderr)
            time.sleep(2 * (attempt + 1))
    print("[WARN] Could not deliver ntfy notification; continuing so dashboard still publishes.", file=sys.stderr)


def send_ntfy_photo_alert(
    cfg: dict[str, Any],
    item: Listing,
    badge: str,
    subtitle: str,
    benchmarks: dict[str, int],
    priority: str = "default",
) -> None:
    ntfy_cfg = cfg.get("ntfy", {})
    topic = (os.environ.get("NTFY_TOPIC") or ntfy_cfg.get("topic") or "").strip()
    if not topic:
        return
    server = ntfy_cfg.get("server", "https://ntfy.sh").rstrip("/")
    url = f"{server}/{urllib.parse.quote(topic)}"

    meta = model_meta_map(cfg).get(item.model_group, {})
    sav = compute_savings(item, benchmarks, cfg)
    sav_part = f" | {sav['label']}" if sav["label"] else ""
    title = f"{badge}: {item.title} - {fmt_isk_short(item.price_isk)}"
    body = f"{subtitle}{sav_part} | {fmt_km(item.mileage_km)} | {item.dealer}"

    headers = {
        "Title": ascii_header(title),
        "Priority": priority,
        "Tags": "sparkles,car" if "NEW" in badge else "chart_with_downwards_trend,car",
        "Click": item.url,
        "Actions": ascii_header(f"view, Open Listing, {item.url}"),
    }
    photo_url = item.image_url or meta.get("fallback_image", "")
    if photo_url:
        headers["Attach"] = photo_url

    for attempt in range(2):
        try:
            req = urllib.request.Request(url, data=body.encode("utf-8"), method="POST", headers=headers)
            with urllib.request.urlopen(req, timeout=15) as resp:
                print(f"[OK] Sent photo alert for {item.title} (HTTP {resp.status})")
                return
        except Exception as e:
            print(f"[WARN] Photo alert attempt {attempt + 1} failed for {item.title}: {e}", file=sys.stderr)
            time.sleep(1.5)


def send_ntfy_compare_links(
    cfg: dict[str, Any],
    listings: list[Listing],
    run_date: str,
) -> None:
    ntfy_cfg = cfg.get("ntfy", {})
    topic = (os.environ.get("NTFY_COMPARE_TOPIC") or "").strip()
    if not topic:
        return
    server = ntfy_cfg.get("server", "https://ntfy.sh").rstrip("/")
    dashboard_url = (os.environ.get("DASHBOARD_URL") or cfg.get("dashboard_url") or "").strip()
    if not dashboard_url:
        return
    base_dash = dashboard_url.rstrip("/") + "/"
    sheet_url = f"{base_dash}sheet.html"
    compare_url = f"{base_dash}compare.html"
    url = f"{server}/{urllib.parse.quote(topic)}"

    used_items = [x for x in listings if x.category == "used_demo"]
    models_with_used = len({x.model_group for x in used_items})
    total_models = len(cfg.get("target_models", []))

    body = (
        f"**{total_models} watched AWD EVs** ({len(used_items)} live used across {models_with_used} models · {run_date})\n\n"
        f"- [One-Page A4 Model Sheet]({sheet_url}) — 1 row per model, New vs. Avg Sale Price\n"
        f"- [Model Comparison Matrix]({compare_url}) — Pros, cons & 5-category scores\n"
        f"- [Live Listings Dashboard]({base_dash}) — All individual cars currently for sale"
    )
    actions = [
        f"view, A4 Model Sheet, {sheet_url}",
        f"view, Model Matrix, {compare_url}",
        f"view, Live Listings, {base_dash}",
    ]
    headers = {
        "Title": ascii_header("EV Watch - comparison"),
        "Priority": "default",
        "Tags": "bar_chart,car",
        "Markdown": "yes",
        "Click": sheet_url,
        "Actions": "; ".join(ascii_header(a) for a in actions),
    }

    for attempt in range(3):
        try:
            req = urllib.request.Request(url, data=body.encode("utf-8"), method="POST", headers=headers)
            with urllib.request.urlopen(req, timeout=15) as resp:
                print(f"[OK] Sent EV Watch - comparison push to {url} (HTTP {resp.status})")
                return
        except Exception as e:
            print(f"[WARN] Compare ntfy attempt {attempt + 1} failed: {e}", file=sys.stderr)
            time.sleep(2 * (attempt + 1))


# ---------------------------------------------------------------------------
# Main entrypoint
# ---------------------------------------------------------------------------

def main() -> int:
    parser = argparse.ArgumentParser(description="Iceland Electric AWD SUV Daily Tracker")
    parser.add_argument("--dry-run", action="store_true", help="Fetch live data and render without saving state or notifying")
    parser.add_argument("--no-notify", action="store_true", help="Save state, web dashboard & reports without sending ntfy push")
    parser.add_argument("--render-only", action="store_true", help="Re-render docs/index.html & preview PNG from existing data/state.json")
    parser.add_argument("--test-visual", action="store_true", help="Render from state.json and push to ntfy")
    args = parser.parse_args()

    cfg = json.loads(CONFIG_PATH.read_text(encoding="utf-8"))
    now = datetime.now(timezone.utc)
    run_date = now.strftime("%Y-%m-%d")
    now_iso = now.isoformat()
    prev_state = load_state()

    if args.render_only or args.test_visual:
        meta_by_model = model_meta_map(cfg)
        target_names = set(meta_by_model.keys())
        listings = []
        for row in prev_state.get("listings", {}).values():
            if row.get("model_group") not in target_names:
                continue
            row = dict(row)
            row.setdefault("image_url", "")
            if not row["image_url"]:
                row["image_url"] = meta_by_model.get(row["model_group"], {}).get("fallback_image", "")
            listings.append(Listing(**row))
        diff = {"is_first_run": False, "last_run": prev_state.get("last_run"), "new_items": [], "price_changes": [], "removed_items": []}
        errors: list[str] = []
    else:
        exclusions = compile_exclusions(cfg)
        all_listings: list[Listing] = []
        errors = []
        prev_by_source: dict[str, list[Listing]] = {}
        for row in prev_state.get("listings", {}).values():
            r = dict(row)
            r.setdefault("image_url", "")
            prev_by_source.setdefault(r.get("source", ""), []).append(Listing(**r))

        bilasolur_ok = False
        for name, fn in [
            ("bilasolur.is", fetch_bilasolur),
            ("notadir.is", fetch_notadir),
            ("allirbilar.is", fetch_allirbilar),
            ("auto.is", fetch_auto_is),
            ("veldurafbil.is", fetch_veldurafbil),
        ]:
            print(f"[SCAN] Fetching {name}...", file=sys.stderr)
            found, errs = fn(cfg, exclusions)
            print(f"[SCAN] {name}: {len(found)} matches, {len(errs)} error(s)", file=sys.stderr)
            if name == "bilasolur.is" and not errs:
                bilasolur_ok = True
            # Carry forward previous listings from a source if it transiently errored with 0 results
            if errs and not found and prev_by_source.get(name):
                print(f"[WARN] Carrying forward {len(prev_by_source[name])} cached listing(s) for {name} to prevent false removals.", file=sys.stderr)
                found = prev_by_source[name]
            all_listings.extend(found)
            # Suppress noisy allirbilar 429 warning on cloud IPs when bilasolur.is succeeded
            if name == "allirbilar.is" and bilasolur_ok and errs:
                print("[INFO] allirbilar.is rate-limited on cloud IP; covered by bilasolur.is.", file=sys.stderr)
            else:
                errors.extend(errs)

        listings = deduplicate(all_listings)
        diff = compute_diff(prev_state, listings)

    history = update_history(prev_state, listings, run_date)
    benchmarks = build_new_price_benchmarks(listings, cfg)

    REPORTS_DIR.mkdir(parents=True, exist_ok=True)
    DOCS_DIR.mkdir(parents=True, exist_ok=True)

    # 0. Cache same-origin thumbnails into docs/thumbs/ so photos always load on phones
    if args.render_only:
        thumb_dir = DOCS_DIR / "thumbs"
        thumb_map = {}
        for it in listings:
            fname = f"{re.sub(r'[^a-zA-Z0-9_-]', '_', it.uid)}.jpg"
            if (thumb_dir / fname).exists():
                thumb_map[it.uid] = f"thumbs/{fname}"
    else:
        thumb_map = sync_local_thumbs(listings, cfg)

    # 1. Build responsive interactive GitHub Pages web app (docs/index.html) & A4 one-page sheet (docs/sheet.html)
    webapp_html = build_interactive_webapp(listings, diff, history, benchmarks, thumb_map, cfg, run_date, now_iso)
    (DOCS_DIR / "index.html").write_text(webapp_html, encoding="utf-8")
    a4_html = build_a4_sheet_page(listings, diff, history, benchmarks, thumb_map, cfg, run_date, now_iso)
    (DOCS_DIR / "sheet.html").write_text(a4_html, encoding="utf-8")
    (DOCS_DIR / ".nojekyll").write_text("", encoding="utf-8")

    if not args.render_only:
        # 2. Render compact Retina preview PNG for ntfy push notification
        preview_html, est_height = build_preview_card_html(listings, diff, history, benchmarks, thumb_map, cfg, run_date)
        preview_html_path = REPORTS_DIR / "preview_card.html"
        png_path = REPORTS_DIR / "daily_card.png"
        preview_html_path.write_text(preview_html, encoding="utf-8")
        png_ok = render_png_card(preview_html_path, png_path, est_height)
    else:
        png_path = REPORTS_DIR / "daily_card.png"
        png_ok = False

    # 3. Markdown report & state snapshot
    report_md = build_markdown_report(listings, diff, history, benchmarks, errors, cfg, run_date)
    if not args.dry_run and not args.render_only and not args.test_visual:
        (REPORTS_DIR / f"{run_date}.md").write_text(report_md, encoding="utf-8")
        (REPORTS_DIR / "latest.md").write_text(report_md, encoding="utf-8")
        save_state(listings, history, now_iso)

    print(report_md)

    ntfy_cfg = cfg.get("ntfy", {})
    has_changes = bool(diff["new_items"] or diff["price_changes"] or diff["removed_items"] or diff["is_first_run"])
    heartbeat_day = ntfy_cfg.get("quiet_mode_heartbeat_weekday")
    is_heartbeat = isinstance(heartbeat_day, int) and now.weekday() == heartbeat_day
    should_notify = (
        args.test_visual
        or (
            not args.dry_run
            and not args.no_notify
            and not args.render_only
            and ntfy_cfg.get("enabled", False)
            and (has_changes or ntfy_cfg.get("notify_when_no_changes", True) or is_heartbeat)
        )
    )

    if should_notify:
        send_ntfy_notification(cfg, png_path if png_ok else None, listings, diff, benchmarks, run_date)
        is_manual = os.environ.get("GITHUB_EVENT_NAME") == "workflow_dispatch"
        if is_manual or has_changes or is_heartbeat or args.test_visual:
            send_ntfy_compare_links(cfg, listings, run_date)
        if ntfy_cfg.get("send_change_photo_cards", True) and not args.test_visual:
            for item in diff["new_items"][:3]:
                prio = "high" if item.tier == "primary" else "default"
                badge = "NEW <=6M" if item.tier == "primary" else "NEW LISTING"
                send_ntfy_photo_alert(cfg, item, badge, f"Newly listed ({item.source})", benchmarks, priority=prio)
            for ch in [c for c in diff["price_changes"] if c["delta"] < 0][:3]:
                item = ch["item"]
                prio = "high" if item.tier == "primary" else "default"
                send_ntfy_photo_alert(
                    cfg,
                    item,
                    "PRICE DROP",
                    f"{fmt_isk(ch['old_price'])} -> {fmt_isk(ch['new_price'])}",
                    benchmarks,
                    priority=prio,
                )

    return 0


if __name__ == "__main__":
    raise SystemExit(main())
