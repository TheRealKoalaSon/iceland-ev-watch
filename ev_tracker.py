#!/usr/bin/env python3
"""
Icelandic Electric AWD SUV Daily Tracker (Interactive Web Dashboard Edition)
----------------------------------------------------------------------------
Zero-dependency (Python 3.10+ stdlib) tracker that:
  1. Queries live Icelandic car portals per individual listing:
     - allirbilar.is  (Iceland-wide dealer aggregator)
     - notadir.is     (Askja Notaðir JSON API with exact registration month)
     - auto.is        (Private & extra dealer listings)
     - veldurafbil.is (Brand-new & EV-grant dealer offers in Iceland)
  2. Filters to pure electric, AWD, <= 24 months old, <= 50,000 km, sorted by
     budget tier (<= 6M Primary, 6M-8.5M Tentative) and personal priority
     (#1 Kia EV5 -> #2 Hyundai Ioniq 5 -> #3 VW ID.4 -> Untested).
  3. Computes day-over-day diffs (new listings, price drops, sold cars).
  4. Publishes a responsive mobile-first interactive web app (`docs/index.html`)
     for GitHub Pages (zero downloads; every car photo & name is clickable).
  5. Renders a crisp Retina visual preview PNG (`reports/daily_card.png`) and
     pushes a clean ntfy.sh alert to your phone that taps straight into the
     live interactive web dashboard.
"""

from __future__ import annotations

import argparse
import base64
import html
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


def fetch_image_data_uri(url: str, fallback_url: str = "") -> str:
    for candidate in [url, fallback_url]:
        if not candidate:
            continue
        try:
            req = urllib.request.Request(candidate, headers=HEADERS)
            with urllib.request.urlopen(req, timeout=10) as resp:
                raw = resp.read()
                if len(raw) < 500:
                    continue
                ct = (resp.headers.get("Content-Type") or "image/jpeg").split(";")[0].strip()
                if not ct.startswith("image/"):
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
            if inner.startswith("http"):
                return inner
            return urllib.parse.urljoin(base_origin, inner)
    if src.startswith("//"):
        return "https:" + src
    if src.startswith("/"):
        return urllib.parse.urljoin(base_origin, src)
    return src


# ---------------------------------------------------------------------------
# Filtering, ranking & formatting helpers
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
# Deduplication & Diff Engine
# ---------------------------------------------------------------------------

ALLOWED_LISTING_DOMAINS = {
    "allirbilar.is",
    "www.allirbilar.is",
    "notadir.is",
    "www.notadir.is",
    "auto.is",
    "www.auto.is",
    "veldurafbil.is",
    "www.veldurafbil.is",
}


def is_trusted_listing_url(url: str) -> bool:
    """Strictly verify every outbound car link uses HTTPS on an allowlisted Icelandic portal."""
    try:
        parsed = urllib.parse.urlparse(url)
        return parsed.scheme == "https" and parsed.netloc.lower() in ALLOWED_LISTING_DOMAINS
    except Exception:
        return False


def deduplicate(listings: list[Listing]) -> list[Listing]:
    priority = {"notadir.is": 0, "allirbilar.is": 1, "auto.is": 2, "veldurafbil.is": 3}
    trusted = [x for x in listings if is_trusted_listing_url(x.url)]
    sorted_items = sorted(trusted, key=lambda x: (priority.get(x.source, 9), x.price_isk))

    kept: list[Listing] = []
    fingerprints: dict[tuple[Any, ...], Listing] = {}
    for item in sorted_items:
        if item.category == "new_offer":
            kept.append(item)
            continue
        km_bucket = round(item.mileage_km / 1000) if item.mileage_km is not None else None
        fp = (item.model_group, item.year, item.price_isk, km_bucket)
        if fp in fingerprints and fingerprints[fp].source != item.source:
            existing = fingerprints[fp]
            if not existing.image_url and item.image_url:
                existing.image_url = item.image_url
            if item.source not in existing.extra:
                existing.extra = f"{existing.extra} · also on {item.source}".strip(" ·")
            continue
        fingerprints[fp] = item
        kept.append(item)
    return kept


def load_state() -> dict[str, Any]:
    if not STATE_PATH.exists():
        return {"last_run": None, "listings": {}}
    return json.loads(STATE_PATH.read_text(encoding="utf-8"))


def save_state(listings: list[Listing], now_iso: str) -> None:
    DATA_DIR.mkdir(parents=True, exist_ok=True)
    payload = {
        "last_run": now_iso,
        "listings": {item.uid: asdict(item) for item in listings},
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

def build_interactive_webapp(
    listings: list[Listing],
    diff: dict[str, Any],
    cfg: dict[str, Any],
    run_date: str,
    run_time_utc: str,
) -> str:
    """Build a responsive mobile-first web dashboard where every car card is directly clickable."""
    meta_by_model = model_meta_map(cfg)
    primary_cap = cfg["primary_max_price_isk"]
    tentative_cap = cfg["tentative_max_price_isk"]
    cut_y, cut_m = rolling_cutoff(cfg["max_age_months"])

    used_all = sort_by_priority([x for x in listings if x.category == "used_demo"], cfg)
    new_all = sort_by_priority([x for x in listings if x.category == "new_offer"], cfg)

    used_p_cnt = sum(1 for x in used_all if x.tier == "primary")
    used_t_cnt = sum(1 for x in used_all if x.tier == "tentative")

    def pack_item(it: Listing) -> dict[str, Any]:
        meta = meta_by_model.get(it.model_group, {})
        prio = model_priority(it.model_group, cfg)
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
            "km": it.mileage_km if it.mileage_km is not None else -1,
            "kmShort": fmt_km_short(it.mileage_km),
            "dealer": it.dealer,
            "url": it.url,
            "source": it.source,
            "listedInfo": it.listed_info,
            "extra": it.extra,
            "image": it.image_url or meta.get("fallback_image", ""),
            "fallbackImage": meta.get("fallback_image", ""),
            "priority": prio,
            "priorityLabel": meta.get("priority_label") or "UNTESTED",
            "clearance": meta.get("clearance", ""),
            "boot": meta.get("boot", ""),
            "audio": meta.get("audio", ""),
        }

    payload = {
        "runDate": run_date,
        "runTimeUtc": run_time_utc,
        "primaryCap": primary_cap,
        "tentativeCap": tentative_cap,
        "maxKm": cfg["max_mileage_km"],
        "cutoff": f"{cut_y}-{cut_m:02d}+",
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
    padding: max(16px, env(safe-area-inset-top)) 14px max(28px, env(safe-area-inset-bottom));
  }}
  .wrap {{ max-width: 760px; width: 100%; margin: 0 auto; }}
  a {{ color: inherit; text-decoration: none; }}

  .header {{ display: flex; flex-wrap: wrap; justify-content: space-between; align-items: flex-start; gap: 8px; margin-bottom: 10px; }}
  .brand {{ font-size: 11px; font-weight: 800; letter-spacing: 1.5px; color: var(--cyan); text-transform: uppercase; }}
  h1 {{ font-size: 22px; font-weight: 800; letter-spacing: -0.4px; margin-top: 2px; }}
  .date-pill {{
    background: rgba(56, 189, 248, 0.14); border: 1px solid rgba(56, 189, 248, 0.35);
    color: #7dd3fc; font-size: 12px; font-weight: 700; padding: 5px 11px; border-radius: 999px; white-space: nowrap;
  }}
  .sub {{ font-size: 12px; color: var(--muted); margin-bottom: 14px; line-height: 1.4; }}

  .kpis {{ display: grid; grid-template-columns: repeat(4, 1fr); gap: 8px; margin-bottom: 14px; }}
  .kpi {{
    background: var(--card); border: 1px solid var(--border);
    border-radius: 12px; padding: 10px 10px; text-align: left;
  }}
  .kpi.glow {{ border-color: rgba(16, 185, 129, 0.55); background: rgba(6, 78, 59, 0.35); }}
  .kpi-num {{ font-size: 22px; font-weight: 800; line-height: 1.1; }}
  .kpi-num.emerald {{ color: var(--emerald); }}
  .kpi-num.amber {{ color: var(--amber); }}
  .kpi-num.cyan {{ color: var(--cyan); }}
  .kpi-num.rose {{ color: var(--rose); }}
  .kpi-lbl {{ font-size: 10px; font-weight: 700; color: var(--muted); margin-top: 3px; text-transform: uppercase; letter-spacing: 0.3px; }}

  .diff-box {{
    background: var(--card); border: 1px solid var(--border);
    border-radius: 14px; padding: 12px 14px; margin-bottom: 16px; font-size: 13px;
  }}
  .diff-box.hot {{ border-color: rgba(52, 211, 153, 0.45); }}
  .diff-title {{ font-size: 11px; font-weight: 800; letter-spacing: 0.9px; text-transform: uppercase; color: var(--muted); margin-bottom: 8px; }}
  .diff-row {{ display: flex; align-items: center; gap: 8px; padding: 6px 0; border-top: 1px solid rgba(148,163,184,0.1); }}
  .diff-row:first-of-type {{ border-top: none; padding-top: 0; }}
  .diff-link {{ flex: 1; font-weight: 600; color: #f1f5f9; }}
  .diff-link:hover {{ color: var(--cyan); }}
  .diff-price {{ font-weight: 800; white-space: nowrap; }}
  .tag {{ font-size: 10px; font-weight: 800; padding: 2px 7px; border-radius: 5px; letter-spacing: 0.4px; }}
  .tag.emerald {{ background: #059669; color: #ecfdf5; }}
  .tag.amber {{ background: #d97706; color: #fffbeb; }}
  .tag.rose {{ background: #e11d48; color: #fff1f2; }}

  .controls {{
    display: flex; flex-wrap: wrap; justify-content: space-between; align-items: center;
    gap: 8px; margin-bottom: 14px; position: sticky; top: 0; z-index: 10;
    background: rgba(11, 17, 32, 0.88); backdrop-filter: blur(10px);
    padding: 8px 0;
  }}
  .tabs {{ display: flex; gap: 6px; overflow-x: auto; }}
  .tab {{
    background: rgba(30, 41, 59, 0.8); color: #cbd5e1; border: 1px solid var(--border);
    border-radius: 999px; padding: 7px 13px; font-size: 12.5px; font-weight: 700; cursor: pointer; white-space: nowrap;
  }}
  .tab.active {{ background: #0284c7; border-color: #38bdf8; color: #fff; }}
  .sort-sel {{
    background: rgba(30, 41, 59, 0.95); color: #e2e8f0; border: 1px solid var(--border);
    border-radius: 999px; padding: 7px 12px; font-size: 12px; font-weight: 600; cursor: pointer;
  }}

  .sec-hdr {{
    font-size: 11px; font-weight: 800; letter-spacing: 0.8px; text-transform: uppercase;
    color: var(--muted); margin: 16px 0 10px; display: flex; flex-wrap: wrap; justify-content: space-between; gap: 4px;
  }}
  .list {{ display: flex; flex-direction: column; gap: 11px; }}
  .car-card {{
    display: flex; gap: 12px; padding: 11px;
    background: var(--card); border: 1px solid var(--border);
    border-radius: 15px; transition: transform 0.12s ease, border-color 0.15s ease;
  }}
  .car-card:hover, .car-card:active {{ transform: translateY(-1px); border-color: rgba(56, 189, 248, 0.55); }}
  .car-card.primary {{
    border-color: rgba(52, 211, 153, 0.55);
    background: linear-gradient(135deg, rgba(6, 78, 59, 0.42), rgba(30, 41, 59, 0.85));
  }}
  .thumb {{
    position: relative; width: 148px; height: 106px; flex-shrink: 0;
    border-radius: 10px; overflow: hidden; background: #1e293b;
  }}
  .thumb img {{ width: 100%; height: 100%; object-fit: cover; display: block; }}
  .pill {{
    position: absolute; font-size: 9px; font-weight: 800; padding: 2px 6px;
    border-radius: 5px; letter-spacing: 0.4px;
  }}
  .pill.top {{ top: 6px; left: 6px; }}
  .pill.bot {{ bottom: 6px; left: 6px; }}
  .pill.primary {{ background: #10b981; color: #022c22; }}
  .pill.tentative {{ background: rgba(15, 23, 42, 0.84); color: var(--amber); border: 1px solid rgba(251, 191, 36, 0.45); }}
  .pill.new-offer {{ background: rgba(14, 165, 233, 0.92); color: #082f49; }}
  .pill.p1 {{ background: #f59e0b; color: #1c1917; }}
  .pill.p2 {{ background: #38bdf8; color: #082f49; }}
  .pill.p3 {{ background: #a78bfa; color: #1e1b4b; }}
  .pill.p-other {{ background: rgba(15, 23, 42, 0.8); color: #94a3b8; border: 1px solid rgba(148, 163, 184, 0.3); }}

  .body {{ flex: 1; min-width: 0; display: flex; flex-direction: column; justify-content: space-between; }}
  .top-row {{ display: flex; justify-content: space-between; align-items: flex-start; gap: 8px; }}
  .title {{ font-size: 14.5px; font-weight: 700; line-height: 1.25; }}
  .price {{ font-size: 15.5px; font-weight: 800; white-space: nowrap; }}
  .price.primary {{ color: var(--emerald); }}
  .price.tentative {{ color: var(--amber); }}
  .price.new-offer {{ color: var(--cyan); }}
  .meta {{ font-size: 12px; color: var(--muted); margin-top: 3px; line-height: 1.35; }}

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
  .cta {{ font-size: 11px; font-weight: 700; color: var(--cyan); margin-top: 4px; }}
  .empty {{ padding: 24px; text-align: center; color: var(--muted); background: var(--card); border-radius: 14px; font-size: 13.5px; }}
  .footer {{ margin-top: 22px; font-size: 11px; color: #64748b; display: flex; flex-wrap: wrap; justify-content: space-between; gap: 6px; }}

  @media (max-width: 560px) {{
    .car-card {{ flex-direction: column; gap: 10px; }}
    .thumb {{ width: 100%; height: 185px; }}
    .kpis {{ grid-template-columns: repeat(2, 1fr); }}
    .top-row {{ gap: 6px; }}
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
    <div class="date-pill" id="runDate"></div>
  </div>
  <div class="sub" id="subLine"></div>

  <div class="kpis" id="kpis"></div>
  <div id="diffContainer"></div>

  <div class="controls">
    <div class="tabs" id="tabs">
      <button class="tab active" data-filter="all">All</button>
      <button class="tab" data-filter="primary">&le; 6.0M</button>
      <button class="tab" data-filter="used_demo">Used &amp; Demo</button>
      <button class="tab" data-filter="new_offer">New Offers</button>
    </div>
    <select class="sort-sel" id="sortSel" aria-label="Sort cars">
      <option value="priority">Sort: My Priority (#1 EV5)</option>
      <option value="price">Sort: Lowest Price</option>
      <option value="km">Sort: Lowest Mileage</option>
    </select>
  </div>

  <div id="cardsRoot"></div>

  <div class="footer">
    <span>Tap any car card to open the live listing &bull; Updated daily 08:00 Iceland time</span>
    <span>2-crate target: 102 &times; 67.5 &times; 47 cm</span>
  </div>
</div>

<script>
const DATA = {data_json};

let activeFilter = 'all';
let activeSort = 'priority';

function esc(s) {{
  return String(s ?? '').replace(/[&<>"']/g, m => ({{'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}}[m]));
}}

function renderHeader() {{
  document.getElementById('runDate').textContent = DATA.runDate;
  document.getElementById('subLine').textContent =
    `Pure Electric · AWD · Max 24 mo (${{DATA.cutoff}}) · ≤ ${{(DATA.maxKm/1000).toFixed(0)}}k km · Target ≤ 6.0M ISK (Tentative ≤ 8.5M) · Updated ${{DATA.runTimeUtc.slice(11,16)}} UTC`;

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
    if (activeSort === 'price') return a.price - b.price || a.priority - b.priority;
    if (activeSort === 'km') {{
      const ka = a.km < 0 ? 999999 : a.km;
      const kb = b.km < 0 ? 999999 : b.km;
      return ka - kb || a.price - b.price;
    }}
    const ta = a.tier === 'primary' ? 0 : 1;
    const tb = b.tier === 'primary' ? 0 : 1;
    return ta - tb || a.priority - b.priority || a.price - b.price;
  }});
}}

function cardHtml(it) {{
  const isNew = it.category === 'new_offer';
  const isPrimary = it.tier === 'primary';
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

  const specs = [
    it.clearance ? `<span class="spec">Clearance: ${{esc(it.clearance)}}</span>` : '',
    it.boot ? `<span class="spec">Boot: ${{esc(it.boot)}}</span>` : '',
    it.audio ? `<span class="spec">Audio: ${{esc(it.audio)}}</span>` : '',
  ].filter(Boolean).join('');

  return `
    <a class="car-card ${{isPrimary && !isNew ? 'primary' : ''}}" href="${{esc(it.url)}}" target="_blank" rel="noopener">
      <div class="thumb">
        <img src="${{esc(it.image)}}" alt="${{esc(it.title)}}" loading="lazy" onerror="this.onerror=null;this.src='${{esc(it.fallbackImage)}}'" />
        ${{topPill}}
        <span class="pill bot ${{prioCls}}">${{esc(it.priorityLabel)}}</span>
      </div>
      <div class="body">
        <div>
          <div class="top-row">
            <div class="title">${{esc(it.title)}}</div>
            <div class="price ${{priceCls}}">${{esc(it.priceShort)}}</div>
          </div>
          <div class="meta">${{esc(metaParts.filter(Boolean).join(' · '))}}</div>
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
  let filtered = DATA.items;
  if (activeFilter === 'primary') filtered = DATA.items.filter(x => x.tier === 'primary');
  else if (activeFilter === 'used_demo') filtered = DATA.items.filter(x => x.category === 'used_demo');
  else if (activeFilter === 'new_offer') filtered = DATA.items.filter(x => x.category === 'new_offer');

  if (!filtered.length) {{
    root.innerHTML = `<div class="empty">No cars currently match this filter.</div>`;
    return;
  }}

  if (activeFilter === 'all') {{
    const used = sortList(filtered.filter(x => x.category === 'used_demo'));
    const news = sortList(filtered.filter(x => x.category === 'new_offer'));
    let html = '';
    html += `<div class="sec-hdr"><span>Used &amp; Demo AWD (${{used.length}})</span><span>#1 EV5 &bull; #2 Ioniq 5 &bull; #3 ID.4</span></div>`;
    html += used.length ? `<div class="list">${{used.map(cardHtml).join('')}}</div>` : `<div class="empty">No used/demo AWD EVs under 8.5M right now.</div>`;
    html += `<div class="sec-hdr"><span>New / EV-Grant Dealer Offers (${{news.length}})</span><span>veldurafbil.is</span></div>`;
    html += `<div class="list">${{news.map(cardHtml).join('')}}</div>`;
    root.innerHTML = html;
  }} else {{
    const sorted = sortList(filtered);
    root.innerHTML = `<div class="list">${{sorted.map(cardHtml).join('')}}</div>`;
  }}
}}

document.getElementById('tabs').addEventListener('click', e => {{
  const btn = e.target.closest('.tab');
  if (!btn) return;
  document.querySelectorAll('.tab').forEach(b => b.classList.remove('active'));
  btn.classList.add('active');
  activeFilter = btn.dataset.filter;
  renderCards();
}});
document.getElementById('sortSel').addEventListener('change', e => {{
  activeSort = e.target.value;
  renderCards();
}});

renderHeader();
renderDiff();
renderCards();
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
    cfg: dict[str, Any],
    run_date: str,
) -> tuple[str, int]:
    """Compact dark-mode PNG graphic preview card attached to the ntfy notification."""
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
    used_shown = (used_p + used_t)[:6]
    new_shown = new_offers[:6]
    for item in used_shown + new_shown:
        if item.uid not in img_cache:
            fb = meta_by_model.get(item.model_group, {}).get("fallback_image", "")
            img_cache[item.uid] = fetch_image_data_uri(item.image_url, fb)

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
        changes_html = '<div class="banner calm"><span class="dot slate"></span><div><strong>No changes since yesterday</strong> — tap notification to browse &amp; click any car.</div></div>'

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
            badges = [
                f'<span class="spec">Clearance: {esc(meta["clearance"])}</span>' if meta.get("clearance") else "",
                f'<span class="spec">Boot: {esc(meta["boot"])}</span>' if meta.get("boot") else "",
                f'<span class="spec">Audio: {esc(meta["audio"])}</span>' if meta.get("audio") else "",
            ]
            img_src = img_cache.get(it.uid, "")
            img_tag = f'<img src="{img_src}" />' if img_src else '<div class="no-img">EV</div>'
            dealer_short = it.dealer[:28] + ("..." if len(it.dealer) > 28 else "")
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
    est_height = 186 + (change_rows * 32 + 28) + (used_count * 128 + 38) + (new_rows * 90 + 48 if new_rows else 0) + 36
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
  .car-thumb {{ position: relative; width: 146px; height: 100px; flex-shrink: 0; border-radius: 10px; overflow: hidden; background: #1e293b; }}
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
  .bar-wrap {{ margin: 6px 0 4px; }} .bar-track {{ position: relative; height: 6px; background: rgba(15,23,42,0.85); border-radius: 999px; }}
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

    def render_section(heading: str, items: list[Listing]) -> None:
        lines.append(f"## {heading} ({len(items)})")
        if not items:
            lines.append("_None currently matching._\n")
            return
        lines.append("| Model | Listing | Price | Mileage | Dealer | Notes |")
        lines.append("| :--- | :--- | ---: | ---: | :--- | :--- |")
        for it in sort_by_priority(items, cfg):
            notes = " · ".join(x for x in [it.listed_info, it.extra] if x)
            lines.append(
                f"| {it.model_group} | [{it.title}]({it.url}) | {fmt_isk(it.price_isk)} | "
                f"{fmt_km(it.mileage_km)} | {it.dealer} | {notes} |"
            )
        lines.append("")

    render_section("Used / Demo — Primary Target (<= 6.0M ISK)", [x for x in listings if x.category == "used_demo" and x.tier == "primary"])
    render_section("Used / Demo — Tentative (6.0M - 8.5M ISK)", [x for x in listings if x.category == "used_demo" and x.tier == "tentative"])
    render_section("New Dealer Offers — Primary Target (<= 6.0M ISK)", [x for x in listings if x.category == "new_offer" and x.tier == "primary"])
    render_section("New Dealer Offers — Tentative (6.0M - 8.5M ISK)", [x for x in listings if x.category == "new_offer" and x.tier == "tentative"])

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
    run_date: str,
) -> None:
    ntfy_cfg = cfg.get("ntfy", {})
    topic = os.environ.get("NTFY_TOPIC") or ntfy_cfg.get("topic", "").strip()
    server = ntfy_cfg.get("server", "https://ntfy.sh").rstrip("/")
    dashboard_url = (os.environ.get("DASHBOARD_URL") or cfg.get("dashboard_url") or "").strip()
    url = f"{server}/{urllib.parse.quote(topic)}"

    used_p = sort_by_priority([x for x in listings if x.category == "used_demo" and x.tier == "primary"], cfg)
    used_t = sort_by_priority([x for x in listings if x.category == "used_demo" and x.tier == "tentative"], cfg)
    new_cnt = len(diff["new_items"])
    drop_cnt = sum(1 for c in diff["price_changes"] if c["delta"] < 0)
    rem_cnt = len(diff["removed_items"])

    hot_primary = any(x.tier == "primary" for x in diff["new_items"]) or any(
        c["item"].tier == "primary" and c["delta"] < 0 for c in diff["price_changes"]
    )
    priority = "high" if hot_primary else "default"

    if new_cnt or drop_cnt or rem_cnt:
        title = f"EV Watch: +{new_cnt} new, {drop_cnt} drops, -{rem_cnt} sold"
    else:
        title = f"Iceland EV Watch ({run_date})"

    actions: list[str] = []
    if dashboard_url:
        actions.append(f"view, Open EV Dashboard, {dashboard_url}")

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
    if top_item:
        top_short = top_item.model_group.replace(" AWD", "")
        summary_msg = f"Top: {top_short} ({fmt_isk_short(top_item.price_isk)}) | {len(used_p)} <=6M | {len(used_t)} tentative"
    else:
        summary_msg = f"0 used matches | {sum(1 for x in listings if x.category == 'new_offer')} new offers"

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
        headers["Message"] = ascii_header(summary_msg)
        headers["Filename"] = f"iceland-ev-{run_date}.png"
        png_bytes = png_path.read_bytes()
        req = urllib.request.Request(url, data=png_bytes, method="PUT", headers=headers)
        with urllib.request.urlopen(req, timeout=25) as resp:
            print(f"[OK] Sent visual PNG push to {url} (HTTP {resp.status})")
    else:
        req = urllib.request.Request(url, data=summary_msg.encode("utf-8"), method="POST", headers=headers)
        with urllib.request.urlopen(req, timeout=15) as resp:
            print(f"[OK] Sent clean push to {url} (HTTP {resp.status})")


def send_ntfy_photo_alert(
    cfg: dict[str, Any],
    item: Listing,
    badge: str,
    subtitle: str,
    priority: str = "default",
) -> None:
    ntfy_cfg = cfg.get("ntfy", {})
    topic = os.environ.get("NTFY_TOPIC") or ntfy_cfg.get("topic", "").strip()
    server = ntfy_cfg.get("server", "https://ntfy.sh").rstrip("/")
    url = f"{server}/{urllib.parse.quote(topic)}"

    meta = model_meta_map(cfg).get(item.model_group, {})
    title = f"{badge}: {item.title} - {fmt_isk_short(item.price_isk)}"
    body = f"{subtitle} | {fmt_km(item.mileage_km)} | {item.dealer}"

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

    req = urllib.request.Request(url, data=body.encode("utf-8"), method="POST", headers=headers)
    with urllib.request.urlopen(req, timeout=15) as resp:
        print(f"[OK] Sent photo alert for {item.title} (HTTP {resp.status})")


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

    if args.render_only or args.test_visual:
        state = load_state()
        meta_by_model = model_meta_map(cfg)
        listings = []
        for row in state.get("listings", {}).values():
            row.setdefault("image_url", "")
            if not row["image_url"]:
                row["image_url"] = meta_by_model.get(row["model_group"], {}).get("fallback_image", "")
            listings.append(Listing(**row))
        diff = {"is_first_run": False, "last_run": state.get("last_run"), "new_items": [], "price_changes": [], "removed_items": []}
        errors: list[str] = []
    else:
        exclusions = compile_exclusions(cfg)
        all_listings: list[Listing] = []
        errors = []
        for name, fn in [
            ("allirbilar.is", fetch_allirbilar),
            ("notadir.is", fetch_notadir),
            ("auto.is", fetch_auto_is),
            ("veldurafbil.is", fetch_veldurafbil),
        ]:
            print(f"[SCAN] Fetching {name}...", file=sys.stderr)
            found, errs = fn(cfg, exclusions)
            print(f"[SCAN] {name}: {len(found)} matches, {len(errs)} error(s)", file=sys.stderr)
            all_listings.extend(found)
            errors.extend(errs)

        listings = deduplicate(all_listings)
        prev_state = load_state()
        diff = compute_diff(prev_state, listings)

    REPORTS_DIR.mkdir(parents=True, exist_ok=True)
    DOCS_DIR.mkdir(parents=True, exist_ok=True)

    # 1. Build responsive interactive GitHub Pages web app (docs/index.html)
    webapp_html = build_interactive_webapp(listings, diff, cfg, run_date, now_iso)
    (DOCS_DIR / "index.html").write_text(webapp_html, encoding="utf-8")
    (DOCS_DIR / ".nojekyll").write_text("", encoding="utf-8")

    # 2. Render compact Retina preview PNG for ntfy push notification
    preview_html, est_height = build_preview_card_html(listings, diff, cfg, run_date)
    preview_html_path = REPORTS_DIR / "preview_card.html"
    png_path = REPORTS_DIR / "daily_card.png"
    preview_html_path.write_text(preview_html, encoding="utf-8")
    png_ok = render_png_card(preview_html_path, png_path, est_height)

    # 3. Markdown report & state snapshot
    report_md = build_markdown_report(listings, diff, errors, cfg, run_date)
    if not args.dry_run and not args.render_only and not args.test_visual:
        (REPORTS_DIR / f"{run_date}.md").write_text(report_md, encoding="utf-8")
        (REPORTS_DIR / "latest.md").write_text(report_md, encoding="utf-8")
        save_state(listings, now_iso)

    print(report_md)

    ntfy_cfg = cfg.get("ntfy", {})
    has_changes = bool(diff["new_items"] or diff["price_changes"] or diff["removed_items"] or diff["is_first_run"])
    should_notify = (
        args.test_visual
        or (
            not args.dry_run
            and not args.no_notify
            and not args.render_only
            and ntfy_cfg.get("enabled", False)
            and (has_changes or ntfy_cfg.get("notify_when_no_changes", True))
        )
    )

    if should_notify:
        send_ntfy_notification(cfg, png_path if png_ok else None, listings, diff, run_date)
        if ntfy_cfg.get("send_change_photo_cards", True) and not args.test_visual:
            for item in diff["new_items"][:3]:
                prio = "high" if item.tier == "primary" else "default"
                badge = "NEW <=6M" if item.tier == "primary" else "NEW LISTING"
                send_ntfy_photo_alert(cfg, item, badge, f"Newly listed ({item.source})", priority=prio)
            for ch in [c for c in diff["price_changes"] if c["delta"] < 0][:3]:
                item = ch["item"]
                prio = "high" if item.tier == "primary" else "default"
                send_ntfy_photo_alert(
                    cfg,
                    item,
                    "PRICE DROP",
                    f"{fmt_isk(ch['old_price'])} -> {fmt_isk(ch['new_price'])}",
                    priority=prio,
                )

    return 0


if __name__ == "__main__":
    raise SystemExit(main())
