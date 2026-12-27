#!/usr/bin/env python3
"""
market_news.py - gathers US stock market news from several RSS feeds
into a single page (market_news.html), newest first.
While it runs, the page can also search the news of any company by name or
stock number (Xunce, 3317, Tesla...). The search page is only visible on this computer.

Usage:
    python market_news.py                 # build the page once
    python market_news.py --open          # build and open in the browser
    python market_news.py --watch 5       # rebuild every 5 minutes (Ctrl+C to stop)
    python market_news.py --site          # run as a public web site (port from $PORT)
    python market_news.py --lang hy       # open in Armenian (ru = Russian, en = original)

Needs only Python 3.8+ (no extra packages).
"""
import argparse
import html
import json
import os
import re
import sys
import threading
import time
import webbrowser
import zlib
import xml.etree.ElementTree as ET
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timedelta, timezone
from email.utils import parsedate_to_datetime
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from urllib.parse import parse_qs, quote, urlencode, urlsplit
from urllib.request import Request, urlopen

# ---------------------------------------------------------------- settings
# The news come only from these sites. "google:" = found by Google News on that site.
# Format: (site, market the feed covers or "" if several, address).
FEEDS = [
    ("CoinDesk", "crypto", "google:site:coindesk.com when:2d"),
    ("The Block", "crypto", "https://www.theblock.co/rss.xml"),
    ("Cointelegraph", "crypto", "https://cointelegraph.com/rss"),
    ("Decrypt", "crypto", "https://decrypt.co/feed"),
    ("Bloomberg", "", "https://feeds.bloomberg.com/markets/news.rss"),
    ("Bloomberg", "", "https://feeds.bloomberg.com/economics/news.rss"),
    ("Bloomberg", "", "https://feeds.bloomberg.com/technology/news.rss"),
    ("Bloomberg", "crypto", "https://feeds.bloomberg.com/crypto/news.rss"),
    ("Bloomberg", "", "google:site:bloomberg.com when:1d"),
    ("Reuters", "", "google:site:reuters.com (stocks OR shares OR market OR economy OR deal) when:1d"),
    ("Reuters", "", "google:site:reuters.com/business when:1d"),
    ("Financial Times", "", "https://www.ft.com/rss/home"),
    ("Financial Times", "", "https://www.ft.com/markets?format=rss"),
    ("Financial Times", "", "https://www.ft.com/companies?format=rss"),
    ("CNBC", "us", "https://www.cnbc.com/id/10000664/device/rss/rss.html"),
    ("CNBC", "us", "https://www.cnbc.com/id/100003114/device/rss/rss.html"),
    ("CNBC", "", "https://www.cnbc.com/id/20910258/device/rss/rss.html"),
    ("CNBC", "", "https://www.cnbc.com/id/19832390/device/rss/rss.html"),
    ("CNBC", "", "https://www.cnbc.com/id/19794221/device/rss/rss.html"),
    ("Investing.com", "", "https://www.investing.com/rss/news_25.rss"),
    ("Investing.com", "", "https://www.investing.com/rss/news_285.rss"),
    ("Investing.com", "", "https://www.investing.com/rss/news_14.rss"),
    ("Investing.com", "", "https://www.investing.com/rss/news_11.rss"),
    ("Investing.com", "crypto", "https://www.investing.com/rss/news_301.rss"),
]
ALL_SITES = ("(site:reuters.com OR site:bloomberg.com OR site:ft.com OR site:cnbc.com OR site:investing.com "
             "OR site:coindesk.com OR site:theblock.co OR site:cointelegraph.com OR site:decrypt.co)")
FEEDS += [(site, "", f"google:{ALL_SITES} ({words}) when:4d") for site, words in (
    ("Google News (China)", 'intitle:China OR intitle:Chinese OR intitle:"Hong Kong"'),
    ("Google News (Korea)", 'intitle:KOSPI OR intitle:Korea OR intitle:Samsung OR intitle:Hynix OR intitle:Hyundai OR intitle:Seoul'),
    ("Google News (Europe)", 'intitle:Europe OR intitle:European OR intitle:ECB OR intitle:FTSE'),
)]
# How the publishers sign on Google News -> the name shown; anything else is not taken.
SITES = {"bloomberg": "Bloomberg", "reuters": "Reuters", "financial times": "Financial Times", "ft.com": "Financial Times",
         "cnbc": "CNBC", "investing.com": "Investing.com", "coindesk": "CoinDesk", "the block": "The Block",
         "cointelegraph": "Cointelegraph", "decrypt": "Decrypt"}
MAX_AGE = 4              # days; older news are not shown

# Small or empty headlines, never shown.
SMALL_NEWS = [
    r"\b(?:director|officer|CEO|CFO|COO|EVP|SVP|president|chairman|counsel|insiders?|executive|owner|chief)\b.*"
    r"\b(?:sells?|sold|buys?|bought|acquires|purchases)\b.*(?:\bstock|\bshares|\$[\d,.]+\b(?! ?b))",
    r"\$\d{1,3},\d{3}(?!,|\d)(?= (?:in|of|worth|private|stock|shares))",
    r"price target|\bstock rating\b|\brating (?:reiterated|maintained)|initiat\w+ coverage|reiterat|analyst rating",
    r"\b(?:declares?|announces?|raises?|hikes?)\b.*\bdividend|\bdividend of\b|reverse (?:stock )?split|private placement",
    r"transcript|earnings call|to present at|conference call|annual (?:general )?meeting|media kit",
    r"stock price|share news|latest (?:crypto )?news|prediction market$|exchange rate$|latest .* news and analysis",
    r"\b(?:podcast|video|newsletter|quiz|crossword|photos?|in pictures|watch live|live updates|opinion|editorial|letter)\b:?",
    r"here[’']?s (?:what|how|why)|here is|what to (?:know|watch|expect)|things to|how to\b|should you|\bcramer\b|"
    r"stocks? to (?:buy|watch|own)|best (?:stocks|performing|credit)|\btop \d+|^\d+ |our (?:club|portfolio)|\binvesting club\b",
    r"\b(?:technical analysis|price prediction|price analysis|presale|sponsored|morning minute|week ahead|"
    r"daybook|what happened in crypto|markets? daily|horoscope|recipe|gift guide|trend of the year|year in review)\b",
    r"^(?:op-?ed|commentary|analysis|factbox|explainer|exclusive interview|interview|review|state of|cnbc[’']?s|breakingviews)\b|"
    r"\bmorning bid\b|what you need to know|traders react|think twice|in bearish trade|in bullish trade|\bfutures -$|charts and data|side hustle|"
    r"^\S+ (?:falls|climbs) \d+% in",
    r"\b\d+ (?:[\w-]+ )?(?:stories|interviews|predictions|charts|forces|reasons|ways|takeaways|lessons)\b|^\w+ weekly:|\b20\d\d outlook\b",
    # reviews of the past year, lists, lessons, pages that are not articles
    r"\bthe year in\b|year of reckoning|\bin 20\d\d as\b|winners and losers|market winners|\bwild year\b|mostly a myth|review finds|"
    r"reshaped|most-hyped|best-performing|actually works|releases report|surveyed|\bETF$|stock list$|government bonds$|"
    r"\b(?:KPMG|Deloitte|PwC)\b|\b(?:Warriors|Lakers|NBA|NFL)\b",
    # small economies, unless the sum is in billions (checked below)
    r"^(?!.*(?:billion|trillion|\dbn)).*\b(?:Fiji|Peru|Senegal|Sri Lanka|Malaysia|Kenya|Ghana|Nigeria|Latvia|Lithuania|Estonia|"
    r"Chile|Colombia|Ecuador|Bolivia|Uruguay|Paraguay|Pakistan|Bangladesh|Nepal|Zambia|Uganda|Ethiopia|Tunisia|Morocco|"
    r"Croatia|Serbia|Bulgaria|Romania|Slovakia|Slovenia|New Zealand|RBNZ|Philippines|Thailand|Cambodia|Laos|Mongolia)\b",
    r"^(?:why|how|what|who|when|where|is|are|can|will|does|do|should)\b|\?$",
    r"\b(?:que|los|las|del|para|con|una)\b.*\b(?:que|de|el|la|en|los|las)\b",
    r"^(?!.*\b(?:U\.?S\.?|Germany|U\.?K\.?|China|Hong Kong|Korea|Japan)\b).*\b(?:stocks|shares) (?:higher|lower|mixed) at close",
]
# A headline must be about markets, business or an event that moves them.
MARKET_WORDS = (
    r"stocks?|shares?|shareholders?|markets?|bonds?|yields?|treasur(?:y|ies)|rates?|inflation|econom\w+|gdp|central banks?|"
    r"(?-i:Fed|ECB|BOJ|BOE|PBOC|IMF|SEC|CFTC|OPEC\+?|IPO|ETFs?|CEO|AI|EU|GDP|CPI|FDA|M&A)|federal reserve|tariffs?|sanctions?|"
    r"trade|exports?|imports?|oil|crude|brent|gas|lng|gold|silver|copper|commodit\w+|dollar|euro|yuan|yen|currenc\w+|"
    r"deals?|mergers?|acqui\w+|buyout|takeover|stake|listing|earnings|profits?|revenues?|sales|guidance|billion|trillion|"
    r"layoffs?|jobs?|payrolls?|jobless|unemployment|banks?|lenders?|funds?|investors?|chips?|chipmakers?|semiconductors?|"
    r"bankrupt\w*|defaults?|debt|deficit|budget|regulators?|antitrust|nasdaq|dow|s&p|wall street|kospi|nikkei|stoxx|ftse|dax|"
    r"war|invasion|missiles?|airstrikes?|ceasefire|blockade|strait|tankers?|recession|manufactur\w+|factor(?:y|ies)|supply|"
    r"lawsuits?|sue[sd]?|settlement|fined|consumer (?:confidence|spending|prices)|lending|benchmarks?|retail\w*|Iran|Hormuz|Taiwan|"
    r"data cent(?:er|re)s?|automakers?|airlines?|drugmakers?|insurers?|valuation|fundraising|startup|hedge")
TIME_FIX = {"Korea Herald": -9}   # hours: this feed labels Korean time as GMT

# Words that show which market a headline is about.
REGION_WORDS = {
    "cn": r"China|Chinese|Hong Kong|Beijing|Shanghai|Shenzhen|Hang Seng|CSI 300|yuan|renminbi|PBOC|"
          r"Alibaba|Tencent|BYD|Baidu|Xiaomi|SMIC|Huawei|Xunce|Meituan",
    "kr": r"(?<!North )Korean?s?|KOSPI|KOSDAQ|Seoul|Samsung|SK hynix|Hyundai|Kia|(?-i:LG)|(?-i:BOK)",
    "crypto": r"crypto\w*|bitcoin|BTC|ethereum|stablecoins?|altcoins?|blockchain|zcash|solana|dogecoin|"
              r"litecoin|cardano|hyperliquid|algorand|(?-i:XRP|ETH|DeFi|NFTs?)|tokeni[sz]ed|memecoins?|Binance|Coinbase",
    "eu": r"Europe(?:an)?|euro ?zone|(?-i:EU|ECB|UK|DAX|BoE)|Germany|German|France|French|Britain|British|"
          r"London|Italy|Italian|Spain|Spanish|Swiss|Dutch|Nordics?|FTSE|STOXX|CAC 40|Bank of England|"
          r"Stellantis|ASML|Volkswagen|Commerzbank|UniCredit",
}
US_WORDS = (r"OpenAI|Anthropic|SpaceX|Intel|AMD|Micron|Boeing|JPMorgan|Goldman|Palantir|Oracle|Walmart|Pfizer|Nike|"
            r"(?-i:US|USA|FDA|SEC|FTC)|U\.S\.|America|American|Wall Street|Wall St|Nasdaq|S&P|Dow|(?-i:Fed)|"
            r"Federal Reserve|Trump|Congress|White House|Washington|New York")

# Tickers you care about: matching headlines get highlighted.
# Format: "TICKER": ["other names to recognise", ...] (the list may be empty).
WATCHLIST = {
    "NVDA": ["Nvidia"],
    "AAPL": ["Apple"],
    "MSFT": ["Microsoft"],
    "TSLA": ["Tesla"],
    "AMZN": ["Amazon"],
    "GOOGL": ["GOOG", "Google", "Alphabet"],
    "META": ["Meta", "Facebook"],
    "SPY": [],
    "QQQ": [],
}

# Phrases that contain a company name but are about something else.
NOT_COMPANY = ["Apple Hospitality", "Big Apple", "Amazon rainforest",
               "DoorDash (DASH)", "NASDAQ:DASH", "NASDAQ: DASH"]

# "Fed & macro" mark: interest rates, inflation, jobs. Matched against the English title.
MACRO_PATTERNS = [
    r"\b(?-i:Fed)\b", r"\bFederal Reserve\b", r"\bFOMC\b", r"\bFederal Open Market Committee\b",
    r"\bPowell\b", r"\bWarsh\b",
    r"\bcentral banks?\b", r"\b(?-i:ECB|BOJ|BoJ|BOE|BoE)\b", r"\bBank of (England|Japan|Canada)\b",
    r"\b(interest|mortgage|borrowing|policy|benchmark|discount) rates?\b",
    r"\brate[- ](cuts?|hikes?|decisions?|increases?|pause)\b",
    r"\b(cuts?|raises?|hikes?|holds?) (interest )?rates\b",
    r"\b(treasury|bond) yields?\b", r"\btreasury yields?\b",
    r"\b(in|de|dis|stag)flation(ary)?\b", r"\b(?-i:CPI|PPI|PCE)\b",
    r"\b(consumer|producer|wholesale) prices?\b",
    r"\bjobs? (report|data|market|growth|openings|numbers)\b", r"\bjobless\b",
    r"\b(non-?farm )?payrolls?\b", r"\b(un)?employment (rate|report|data|cost)\b",
    r"\bunemployment\b", r"\blabou?r market\b", r"\b(?-i:JOLTS)\b", r"\bwage growth\b",
]

# Screener: stocks that rose at least MIN_RISE percent in a day and had news that day.
MIN_RISE = 3
MAX_MOVERS = 24          # how many stocks the screener shows
MAX_CRYPTO = 10          # how many of them may be cryptocurrencies (their rise is counted over 24 hours)
CRYPTO_CAP = 300e6       # smaller cryptocurrencies are left out (market value, dollars)
MOVER_NEWS = 3           # headlines shown for each of them
# Companies checked besides the WATCHLIST, the day's top US gainers and the tickers named by the news.
STOCKS = {
    "AMD": ["AMD"], "INTC": ["Intel"], "MU": ["Micron"], "AVGO": ["Broadcom"], "TSM": ["TSMC"],
    "NFLX": ["Netflix"], "PLTR": ["Palantir"], "COIN": ["Coinbase"], "ORCL": ["Oracle"], "BA": ["Boeing"],
    "LLY": ["Eli Lilly"], "PFE": ["Pfizer"], "SMCI": ["Super Micro"], "UBER": ["Uber"], "NKE": ["Nike"],
    "9988.HK": ["Alibaba"], "0700.HK": ["Tencent"], "1211.HK": ["BYD"], "9888.HK": ["Baidu"],
    "1810.HK": ["Xiaomi"], "0981.HK": ["SMIC"], "3690.HK": ["Meituan"], "3317.HK": ["Xunce"],
    "005930.KS": ["Samsung Electronics", "Samsung"], "000660.KS": ["SK hynix", "SK Hynix"],
    "005380.KS": ["Hyundai Motor"], "000270.KS": ["Kia"], "066570.KS": ["LG Electronics"],
    "373220.KS": ["LG Energy Solution"], "035420.KS": ["Naver"], "035720.KS": ["Kakao"],
    "ASML.AS": ["ASML"], "SAP.DE": ["SAP"], "SIE.DE": ["Siemens"], "VOW3.DE": ["Volkswagen"],
    "CBK.DE": ["Commerzbank"], "UCG.MI": ["UniCredit"], "RHM.DE": ["Rheinmetall"], "STLAM.MI": ["Stellantis"],
    "MC.PA": ["LVMH"], "KER.PA": ["Kering"], "AIR.PA": ["Airbus"], "NOVO-B.CO": ["Novo Nordisk"],
    "BP.L": ["BP"], "SHEL.L": ["Shell"], "AZN.L": ["AstraZeneca"],
}
# Companies named with an everyday word: these names are looked for in the headlines instead.
OTHER_NAMES = {"MSTR": ["MicroStrategy", "Strategy's", "Strategy\u2019s", "Saylor"]}
# Opinion pieces that are not the reason of any move.
NOT_EVENT = (r"fair value|under ?valued|over ?valued|better value|value stock|featured highlights|zacks|"
             r"\bbuy now\b|should you|stocks? to (?:buy|watch)|bull case|moving average|\bbargain\b|"
             r"trades? at a discount|price performance|compared to|i asked chatgpt|"
             r"trending stock|stock price, news|how to trade|52-week|mark your calendars|market forecast|"
             r"\bvs\b|family office|options market|stay ahead|to present at|stock outlook|market size|"
             r"stock fans|\bquote\b|price prediction|how to buy|live price|price today|presale|prediction market|exchange rate|"
             r"technical|resistance|buyers?\b|spot market|in (?:one|an) hour|24-hour|forecast|market cap\b|"
             r"what happened in crypto|best-performing")
# Headlines that speak about the rise itself usually name its reason.
RISE_WORDS = (r"\b(?:jump|surge|soar|climb|rall(?:y|ies)|rall|gain|rise|spike|pop|rocket)(?:s|ed|ing|ied)?\b|"
              r"\b(?:rising|surging|soaring|rose|higher)\b|\bup \d")

MAX_ITEMS = 420          # how many headlines to show
MAX_FOUND = 40           # how many headlines a company search shows
BATCH = 50               # headlines translated with one request
PORT = 8765              # local address of the page: http://127.0.0.1:8765/
TIMEOUT = 15             # seconds per feed
OUTPUT = Path(__file__).with_name("market_news.html")
CACHE_FILE = Path(__file__).with_name("translate_cache.json")

# Languages on the page's switch, in this order: "ru" = Russian, "hy" = Armenian,
# "en" = original English. Each extra language makes the first run a little longer.
PAGE_LANGS = ["ru", "hy", "en"]
# The language the page opens in the first time; after that it remembers your choice.
DEFAULT_LANG = "ru"
# Armenian is translated from the Russian text: headline slang ("rallies", "tops") survives better.
VIA = {"hy": "ru"}
# Words that the translator takes literally, and what is sent instead.
PLAIN_WORDS = {"curbs": "restrictions", "jumps on": "rises on", "jump on": "rise on"}
# -----------------------------------------------------------------------


def local(tag):
    return tag.rsplit("}", 1)[-1]


def parse_date(text):
    if not text:
        return None
    text = text.strip()
    try:
        dt = parsedate_to_datetime(text)
    except (TypeError, ValueError):
        try:
            dt = datetime.fromisoformat(text.replace("Z", "+00:00"))
        except ValueError:
            return None
    if dt.tzinfo is None:
        dt = dt.replace(tzinfo=timezone.utc)
    return dt


def parse_feed(source, data):
    """Parse RSS or Atom bytes into a list of dicts."""
    root = ET.fromstring(data)
    items = []
    for el in root.iter():
        if local(el.tag) not in ("item", "entry"):
            continue
        title = link = date = None
        symbols = []
        for child in el:
            name = local(child.tag)
            if name == "title":
                title = " ".join(html.unescape(child.text or "").split())
            elif name == "link":
                link = (child.get("href") or child.text or "").strip() or link
            elif name in ("pubDate", "published", "updated", "date"):
                date = date or parse_date(child.text)
            elif name == "category" and "/symbol/" in (child.get("domain") or ""):
                symbols.append(child.get("domain").rsplit("/", 1)[1].upper())
        if title and link and link.startswith(("http://", "https://")):
            items.append({"source": source, "title": title, "link": link, "date": date, "sym": symbols})
    return items


RECENT = {}              # Google News question -> (time, headlines)


def fetch(source_url):
    """Loads a feed. Google News is asked the same thing once in 10 minutes; if it refuses,
    the headlines received before are used."""
    source, url = source_url
    if not url.startswith("google:"):
        return load_feed(source_url)
    when, kept = RECENT.get(url, (0, []))
    if time.time() - when < 600:
        return source, [dict(it) for it in kept], None
    _, items, error = load_feed(source_url)
    if error:
        return source, [dict(it) for it in kept], None if kept else error
    if len(RECENT) > 150:  # forget the oldest questions
        for old in sorted(RECENT, key=lambda u: RECENT[u][0])[:75]:
            RECENT.pop(old, None)
    RECENT[url] = time.time(), [dict(it) for it in items]
    return source, items, None


def load_feed(source_url):
    source, url = source_url
    google = url.startswith("google:")
    if google:
        url = f"https://news.google.com/rss/search?hl=en-US&gl=US&ceid=US:en&q={quote(url[7:])}"
    req = Request(url, headers={"User-Agent": "Mozilla/5.0 (market-news-script)"})
    try:
        with urlopen(req, timeout=TIMEOUT) as resp:
            items = parse_feed(source, resp.read())
    except Exception as exc:  # report and keep going
        return source, [], f"{type(exc).__name__}: {exc}"
    for it in items:
        if google:  # "Headline - Publisher"
            title, sep, publisher = it["title"].rpartition(" - ")
            if sep and title:
                it["title"], it["source"] = title, publisher
        if it["date"] and source in TIME_FIX:
            it["date"] += timedelta(hours=TIME_FIX[source])
    return source, items, None


REGION_RE = {code: re.compile(rf"(?<!\w)(?:{words})(?!\w)", re.I) for code, words in REGION_WORDS.items()}
US_RE = re.compile(rf"(?<!\w)(?:{US_WORDS})(?!\w)", re.I)


def regions_of(title, home):
    """Markets of a headline; `home` is the market its feed covers, "" if several."""
    found = {code for code, rx in REGION_RE.items() if rx.search(title)}
    if home in REGION_RE:
        return found | {home}
    # a US or mixed feed: a story only about another market belongs there, not to the US
    if US_RE.search(title) or tickers_in(title) or (home == "us" and not found):
        found.add("us")
    return found


# pages of price widgets and bets that Google lists among the news
NOT_NEWS_RE = re.compile(r"prediction market$|exchange rate$|stock price\b|share news|share price|news today|:HKG|\bsummary$|company profile|profile and biography|^firstft", re.I)


SMALL_RE = re.compile("|".join(SMALL_NEWS), re.I)
MARKET_RE = re.compile(rf"(?<!\w)(?:{MARKET_WORDS})(?!\w)", re.I)
MILLIONS_RE = re.compile(r"[$\u20ac\u00a3]\s?([\d.,]+)\s?(?:million|mln|M)\b")


def site_of(source):
    """The site's name as shown on the page, or None if it is not one of ours."""
    low = source.lower()
    return next((name for sign, name in SITES.items() if low.startswith(sign)), None)


def is_small(title):
    title = re.sub(r"^(?:EXCLUSIVE|BREAKING|WRAPUP \d+|UPDATE \d+)\W+", "", title)
    if len(title.split()) < 4:
        return True
    if SMALL_RE.search(title) or NOT_NEWS_RE.search(title):
        return True
    sums = [float(x.replace(",", "") or 0) for x in MILLIONS_RE.findall(title) if x.strip(".,")]
    return bool(sums) and max(sums) < 50 and not re.search(r"billion|trillion|\d ?(?:bn|tn|B)\b|hack|exploit", title)


# What ties a headline to stocks or crypto: the assets themselves, ...
ASSET_WORDS = (
    r"stocks?|shares|shareholders?|equit(?:y|ies)|(?-i:IPOs?|ETFs?|SPAC|M&A)|nasdaq|s&p 500|dow jones|wall st(?:reet)?|kospi|nikkei|"
    r"hang seng|stoxx|ftse|dax|short[- ]sellers?|buybacks?|dividends?|hedge funds?|crypto\w*|bitcoin|ether(?:eum)?|stablecoins?|"
    r"tokens?|tokeni[sz]\w+|blockchain|defi|altcoins?|solana|xrp|zcash|"
    # ... what a company does or what happens to it,
    r"earnings|profits?|revenues?|sales|guidance|profit warning|to buy|buys|acquires?|acquisition|merger|takeover|buyout|stake|"
    r"to list|listing|goes public|bankrupt\w*|chapter 11|layoffs|job cuts|recalls?|antitrust|credit rating|valuation|"
    r"(?-i:CEO|CFO|FDA)|chief executive|drugmaker|chipmakers?|automakers?|carmakers?|chips?|semiconductors?|"
    # ... and the few big things that move every stock and coin
    r"(?-i:Fed|FOMC|ECB|BOJ|CPI|OPEC\+?)|federal reserve|interest rates?|rate (?:cuts?|hikes?)|inflation|payrolls|jobless|recession|"
    r"treasury yields?|bond yields?|tariffs?|trade (?:truce|deal|war)|export (?:curbs?|controls?|ban)|rare earths?|"
    r"oil prices?|crude|brent|gold prices?|stock market|bull market|bear market|selloff|sell-off")
# Words above in a headline that is about something else.
NOT_ASSET = (r"\b(?:Fed Ex|potato chips?|car sales tax|boxing day|christmas (?:shopping|sales)|home sales|house prices?|arms sales?|"
             r"football|soccer|NBA|NFL|golf|yacht|wine|art (?:sale|market)|museum|tourists?|pope|air defen[cs]e|gas[- ]buffer|interview tip|army knife|corn|wheat|soybeans?|"
             r"snowstorm|weather|wildfires?|earthquake|shrapnel|protest\w*|election|prison|murder)\b")
ASSET_RE = re.compile(rf"(?<!\w)(?:{ASSET_WORDS})(?!\w)", re.I)
NOT_ASSET_RE = re.compile(NOT_ASSET, re.I)


# In the crypto sites also what happens to a project, though the headline has no word "crypto".
PROJECT_RE = re.compile(r"\b(?:hack\w*|exploit\w*|breach|shuts? down|upgrade|mainnet|airdrop|delist\w*|unlock\w*|lawsuit|sues)\b", re.I)


def about_assets(title):
    """True if the headline is about a stock or a coin, or an event big enough to move them all."""
    if points_of(title) >= 3 or symbols_of({"title": title}):
        return True
    return bool(ASSET_RE.search(title)) and not NOT_ASSET_RE.search(title)


def worth_showing(title):
    return not is_small(title) and about_assets(title)


def collect():
    with ThreadPoolExecutor(max_workers=8) as pool:
        results = list(pool.map(lambda feed: fetch((feed[0], feed[2])), FEEDS))
    oldest = datetime.now(timezone.utc) - timedelta(days=MAX_AGE)
    items, errors = [], []
    for (_, home, _), (source, feed_items, error) in zip(FEEDS, results):
        if error:
            errors.append((source, error))
        for it in newest(feed_items, 100):
            it["source"] = site_of(it["source"])
            it["title"] = re.sub(r" By Reuters$", "", it["title"])
            if it["source"] and it["date"] and it["date"] > oldest and not is_small(it["title"]):
                it["r"] = regions_of(it["title"], home)
                items.append(it)
    items = newest(items, 1000)
    items = [it for it in items if about_assets(it["title"])
             or "crypto" in it["r"] and PROJECT_RE.search(it["title"])][:MAX_ITEMS]
    rate(items)
    return [it for it in items if it["stars"] >= MIN_STARS], errors


# ---------------------------------------------------------- big news
# Every headline gets 1 to 5 stars: how much the event can move the market. Points come from
# the kind of event (BIG_NEWS) and the number of sites that tell the story. How much a price has
# already risen or fallen is not counted: a headline that only tells a price stays low.
ALERT_STARS = 4          # a notification is sent from this many stars
BANKS = r"(?-i:Fed|ECB|BOJ|BOE|PBOC)\b|Federal Reserve|European Central Bank|Bank of (?:Japan|England|Korea)|People[’']s Bank"
BIG_NEWS = [
    (3, r"\btankers?\b.*\b(?:Strait|Hormuz|mines?|on fire|catch fire|attacked|seized)\b"),
    (4, r"\b(?-i:Fed)\b(?: \w+)? (?:cuts?|raises?|hikes?|lifts?|slashes)\b.*\brates?\b|emergency rate (?:cut|hike)"),
    (3, r"\b(?:extends?|extension|agree\w*|signs?|collapses|ends|breaks|suspends?)\b.*\btrade (?:truce|deal|war|agreement|pact)\b|\btrade (?:truce|deal|agreement|pact)\b.*\b(?:extended|signed|collapses|ends|suspended)\b"),
    (3, r"\bTaiwan\b.*\b(?:drills|blockade|invasion)\b|\b(?:drills|blockade|invasion)\b.*\bTaiwan\b"),
    (2.5, r"\b(?:trial|drug)\b.*\b(?:setback|fails?|failed|failure|halted)\b|\bconfirms? (?:an? )?(?:exploit|hack|breach)\b"),
    (3, rf"(?:{BANKS}).*\b(?:cuts?|raises?|hikes?|lifts?|holds?|leaves?|keeps?|slashes)\b.*\brates?\b"),
    (3, r"\b(?:circuit breaker|trading halt\w*|market[- ]wide halt)\b"),
    (3, r"\b(?:files? for (?:bankruptcy|chapter 11)|goes bankrupt|collapses|bailout|defaults? on|emergency (?:rate|meeting|loan))\b"),
    (3, r"\b(?:declares? war|invades?|invasion of|nuclear (?:strike|weapon)|state of emergency|martial law|assassinat\w+)\b"),
    (3, r"\b(?:strikes?|attacks?|bombs?|invades?|blockades?|hits?|closes?)\b.*\b(?:Iran|Israel|Taiwan|Hormuz|Saudi|Gulf|NATO)\b|"
        r"\b(?:Iran|Israel|China|Russia)\b.*\b(?:strikes|attacks|bombs|blockades?|closes)\b.*\b(?:Iran|Israel|Taiwan|Hormuz|Saudi|Gulf|NATO|U\.?S\.?)\b"),
    (1.5, r"\b(?:ceasefire|peace deal|airstrikes?|missiles?|blockade)\b"),
    (2, r"\b(?:bill|curbs?|ban|bans|restrict\w*|retaliat\w+)\b.*\b(?:chips?|exports?|rare earths?)\b|"
        r"\b(?:chips?|exports?|rare earths?)\b.*\b(?:bill|curbs?|ban|bans|restrict\w*|retaliat\w+)\b"),
    (3, r"\b(?:signs?|signed|imposes?|imposed|vetoes)\b.*\b(?:tariffs?|sanctions?|(?:chip|export)\w*(?: \w+)? (?:bill|curbs|ban|controls))\b"),
    (3, r"\b(?:CEO|chief executive|Fed chair\w*)\b.*\b(?:ousted|fired|dies|arrested)\b"),
    (1.5, r"\b(?:to buy|buys|acquires?|to acquire|merger?|takeover|buyout)\b.*\b(?:billion|bn)\b|\bshort[- ]seller\b|\b(?:de)?list(?:s|ed|ing)\b.*\b(?:S&P 500|Nasdaq|Coinbase|Binance)\b"),
    (2, r"\b(?:impose[sd]?|announce[sd]?|approve[sd]?|signs?|passe[sd]|lifts?|bans?|halts?|sends?)\b.*\b(?:tariffs?|sanctions?|export|curbs|chip bill|shutdown)\b"),
    (2, r"\b(?:tariffs?|sanctions?|export (?:curbs|controls?|ban)|chip (?:bill|curbs))\b.*\b(?:approved|passed|signed|imposed|take effect|vetoe[sd])\b"),
    (2, r"\b(?:CEO|chief executive|chairman|Fed chair\w*)\b.*\b(?:resigns?|steps? down|ousted|fired|dies|arrested|charged)\b"),
    (2, r"\b(?:Moody[’']?s|Fitch|S&P(?! 500))\b.*\b(?:cuts|downgrades|strips)\b.*\b(?:rating|to junk)\b|\b(?:cut|downgraded|stripped)\b.* by (?:Moody|Fitch|S&P)"),
    (2, r"\b(?:inflation|CPI|payrolls|jobless|unemployment|GDP)\b.*\b(?:surges?|jumps?|soars?|unexpectedly|hottest|highest|slumps?|shrinks?|contracts?)\b"),
    (3, r"\b(?:hacked|hack|exploit\w*|stolen|drained)\b.*(?:\$\d{2,}[\d.,]*\s?(?:million|M)\b|\bbillion)|\$(?:\d{3}[\d.,]*\s?(?:million|M)|[\d.,]+\s?(?:billion|B))\b.*\b(?:hack|exploit|stolen|drained)\b"),
    (2, r"\bhalts? (?:withdrawals|trading)\b"),
    (1.5, r"\b(?:FDA|regulators?|SEC)\b.*\b(?:approves?|rejects?|clears?|blocks?|charges|sues)\b|\b(?:wins?|gets?) .*\bapproval\b"),
    (1.5, r"\b(?:raises?|cuts?|lowers?|slashes|trims?|hikes?|lifts?|withdraws)\b.*\b(?:guidance|outlook|forecast)\b|profit warning"),
    (1.5, r"\b(?:beats?|misses|tops?)\b.*\b(?:estimates|expectations|earnings|revenue)\b"),
    (1.5, r"\b(?:lawsuit|sue[sd]|antitrust|fraud (?:charges|case|probe)|probe|indict\w+|recall\w*|data breach|cyberattack)\b"),
    (1.5, r"\b(?:lay ?offs?|to cut|cuts?|cutting) .*\bjobs?\b|\b[\d,]+ jobs\b|\bstrike\b.*\bworkers\b"),
    (1.5, r"\b(?:tankers?|pipeline|refinery|OPEC\+?)\b.*\b(?:hit|attack\w*|halts?|cuts?|raises?|output)\b"),
]
BIG_RES = [(points, re.compile(pattern, re.I)) for points, pattern in BIG_NEWS]
MAYBE_RE = re.compile(r"\b(?:may|might|could|would|likely|poised|expect\w*|set (?:to|for)|heads? for|on track|ahead of|await\w*|"
                      r"bets?|eyes|at risk|fears?|forecasts?|predicts?|outlook for|analysts?|analysis|if|since|despite|even after)\b", re.I)
# looks back at a month or a year, or tells a story: nothing new happened
RECAP_RE = re.compile(r"%.* in (?:20\d\d|January|February|March|April|May|June|July|August|September|October|November|December)\b|\b(?:"
                      r"(?:annual|yearly) (?:gain|loss|drop|rise)|years? (?:later|ago|of)|went from|the year|inside|meet the|lessons?|"
                      r"flows? to sanctioned)\b", re.I)
DEAL_RE = re.compile(r"\b(?:to buy|buys|acquires?|to acquire|merger?|takeover|buyout|deal)\b", re.I)
BILLIONS_RE = re.compile(r"[$\u20ac\u00a3]\s?([\d.]+)\s?(?:billion|bn|B)\b")
STOP = set("""after amid from with that this over into more than says said will have been were their about first year
years week today near what when they them near still against under global markets market stocks stock shares news""".split())
ALERTS = []              # big stories, newest first; the page asks for them every minute


def points_of(title):
    score = max((points for points, rx in BIG_RES if rx.search(title)), default=0)
    sums = [float(x) for x in BILLIONS_RE.findall(title) if x.strip(".")]
    if sums and max(sums) >= 10 and DEAL_RE.search(title):
        score = max(score, 3)
    if RECAP_RE.search(title):
        return min(score, 0.5)
    return max(score - 1.5, 0.5) if score and MAYBE_RE.search(title) else score


def words_of(title):
    return {w[:5] for w in re.findall(r"[a-z]{3,}", title.lower()) if len(w) > 3 and w not in STOP}


NAMED_RE = re.compile(r"[$\u20ac\u00a3]\s?[\d.,]+\s?(?:billion|bn|B|trillion|tn)\b")


# A concrete event about a company, a coin or the economy: enough for 2 stars.
EVENT_RE = re.compile(
    r"\b(?:bans?|banned|curbs?|sanctions?|tariffs?|approv\w+|rejects?|clears|finali[sz]es|signs?|signed|fines?|fined|sues?|sued|lawsuit|probes?|"
    r"charged|indict\w+|acquires?|to buy|sells|sold|merger|takeover|buyout|stake|divests?|deal|wins|contract|commitments?|"
    r"files for|(?-i:IPO)|listings?|delist\w*|goes public|hack\w*|exploit\w*|breach|theft|shuts? down|to exit|halts?|suspends?|recalls?|"
    r"cuts|raises|hikes|slashes|lowers|misses|beats|tops|earnings|(?:profits?|revenues?|sales) (?:fall|drop|rise|jump|slump|surge|beat|miss)\w*|"
    r"lay ?offs|job cuts|resigns?|steps down|ousted|appoints|names new|inflation|(?-i:CPI|GDP)|payrolls|jobless|rate (?:cut|hike)s?|"
    r"buybacks?|ETFs? (?:draw|see|post|record|shed|lose)\w*|(?:in|out)flows|opens? .* trading|rolls out .* trading|countermeasures|retaliat\w+|"
    r"ends .* talks|truce|bankrupt\w*|default\w*|credit rating|downgrade[sd]?|outage)\b", re.I)
# The price moved and the headline tells why.
CAUSE_RE = re.compile(r"\b(?:rall\w+|surges?|soars?|jumps?|gains?|rises?|falls?|drops?|slides?|sinks?|slumps?|plunges?|tumbles?|retreats?)\b.* (?:as|after|on|amid) ", re.I)
# Talk about the market, not an event in it.
TALK_RE = re.compile(r"\b(?:inside|why|tests whether|wants?|favou?rs|defends|explores?|could|may|might|hopes?|era|further behind|got back into|"
                     r"chase|myth|says [A-Z]\w+[\u2019']s|we don.?t|our stocks|time to|warning sign|headwinds|tips?|drive to|working group|"
                     r"to recover in|second life|readiness|pay package|lined up|hub by)\b", re.I)
MIN_STARS = 2            # headlines with fewer stars are not shown


def base_points(it):
    """Points of one headline by itself."""
    title = it["title"]
    if RECAP_RE.search(title):
        return 0
    points = points_of(title)
    if points >= 1.5:
        return points
    if not points and TALK_RE.search(title) or not (points or EVENT_RE.search(title) or CAUSE_RE.search(title)):
        return 0
    return max(points, 0.5) if about_assets(title) or "crypto" in it.get("r", ()) else 0


def to_stars(points):
    return 5 if points >= 4 else 4 if points >= 3 else 3 if points >= 1.5 else 2 if points >= 0.5 else 1


def rate(items):
    """Sets it["stars"] and adds the stories with ALERT_STARS or more to ALERTS, each story once."""
    words = [words_of(it["title"]) for it in items]
    own = [base_points(it) for it in items]
    used = set()
    for it, points in zip(items, own):
        it["stars"] = to_stars(points)
    for i in sorted(range(len(items)), key=lambda i: own[i], reverse=True):
        if i in used:
            continue
        same = [j for j in range(len(items)) if j != i and j not in used
                and abs((items[j]["date"] - items[i]["date"]).total_seconds()) < 12 * 3600
                and len(words[i] & words[j]) >= max(3, 0.4 * min(len(words[i]), len(words[j])))]
        others = {items[j]["source"] for j in same} - {items[i]["source"]}
        used.update([i, *same])
        stars = to_stars(own[i] + 0.5 * min(len(others), 4))
        items[i]["stars"] = stars
        for j in same:  # the other headlines of the story: nearly as important
            items[j]["stars"] = max(items[j]["stars"], min(stars - 1, items[j]["stars"] + 1))
        if stars < ALERT_STARS or datetime.now(timezone.utc) - items[i]["date"] > timedelta(hours=30):
            continue
        titles = {items[j]["title"] for j in [i, *same]}
        known = next((a for a in ALERTS if a["titles"] & titles
                      or len(a["words"] & words[i]) >= max(3, 0.4 * min(len(a["words"]), len(words[i])))), None)
        if known:
            known["titles"] |= titles
            known["stars"] = max(known["stars"], stars)
        else:
            ALERTS.insert(0, {"id": f"{zlib.crc32(items[i]['title'].encode()):x}", "titles": titles, "stars": stars,
                              "words": words[i], "item": items[i], "sites": sorted({items[i]["source"]} | others)})
    ALERTS.sort(key=lambda a: a["item"]["date"], reverse=True)
    del ALERTS[30:]


def newest(items, limit):
    """Drops repeated headlines and sorts, newest first."""
    unique = {}
    for it in items:
        first = unique.setdefault(re.sub(r"\W+", "", it["title"].lower()), it)
        if first is not it and "r" in first:  # the same headline from feeds of two markets
            first["r"] = first["r"] | it.get("r", set())
    epoch = datetime(1970, 1, 1, tzinfo=timezone.utc)
    return sorted(unique.values(), key=lambda i: i["date"] or epoch, reverse=True)[:limit]


CACHE_LOCK = threading.Lock()


def load_cache():
    try:
        return json.loads(CACHE_FILE.read_text(encoding="utf-8"))
    except Exception:
        return {}


def translate_text(text, lang, source="en"):
    """Free, unofficial Google Translate endpoint (no key needed). Keeps line breaks."""
    url = ("https://translate.googleapis.com/translate_a/single?client=gtx"
           f"&sl={source}&tl={lang}&dt=t")
    req = Request(url, data=urlencode({"q": text}).encode("ascii"),
                  headers={"User-Agent": "Mozilla/5.0"})
    with urlopen(req, timeout=TIMEOUT) as resp:
        data = json.loads(resp.read().decode("utf-8"))
    return "".join(part[0] for part in data[0] if part and part[0])


def plain(title):
    for word, meaning in PLAIN_WORDS.items():
        title = re.sub(rf"\b{word}\b", meaning, title, flags=re.I)
    return title


def translate_batch(titles, lang, source="en"):
    """Translates several headlines with one request, one per line."""
    lines = translate_text("\n".join(" ".join(t.split()) for t in titles), lang, source).split("\n")
    if len(lines) == len(titles):
        return [line.strip() for line in lines]
    if len(titles) == 1:
        return [" ".join(lines)]
    half = len(titles) // 2  # the lines got mixed up: try smaller groups
    return translate_batch(titles[:half], lang, source) + translate_batch(titles[half:], lang, source)


def translate_items(items, lang):
    """Fills it['tr'][lang]; already-translated headlines come from a local cache."""
    through = VIA.get(lang)
    if through and any(through not in it.get("tr", {}) for it in items):
        translate_items(items, through)
    cache, mark = load_cache(), f"{lang}<{through}" if through else lang
    todo = list(dict.fromkeys(it["title"] for it in items if f"{mark}|{it['title']}" not in cache))

    new, problem = {}, ""
    ready = [x for x in todo if not through or cache.get(f"{through}|{x}")]
    for start in range(0, len(ready), BATCH):
        group = ready[start:start + BATCH]
        texts = [cache[f"{through}|{x}"] if through else plain(x) for x in group]
        try:
            if start:
                time.sleep(2)  # a burst of requests gets refused
            new.update((f"{mark}|{title}", tr)
                       for title, tr in zip(group, translate_batch(texts, lang, through or "en")) if tr)
        except Exception as exc:  # do not insist; the next update tries again
            problem = f" ({type(exc).__name__}: {exc})"
            break
    failed = len(todo) - len(new)
    with CACHE_LOCK:  # re-read: another thread may have saved translations meanwhile
        cache = {**cache, **load_cache(), **new}
        try:
            CACHE_FILE.write_text(
                json.dumps(dict(list(cache.items())[-5000:]), ensure_ascii=False),
                encoding="utf-8")
        except OSError:
            pass
    for it in items:
        it.setdefault("tr", {})[lang] = cache.get(f"{mark}|{it['title']}")
    if failed:
        print(f"   ! {failed} headlines could not be translated to {lang} (shown in English){problem}")


def compile_names(companies):
    """Ticker -> regex. Names match as whole words, as written or in capitals."""
    out = {}
    for ticker, names in companies.items():
        words = {ticker}
        for name in names:
            words.update((name, name.upper()))
        alts = "|".join(re.escape(w) for w in sorted(words, key=len, reverse=True))
        out[ticker] = re.compile(rf"(?<!\w)(?:{alts})(?!\w)")
    return out


WATCH_RE = compile_names(WATCHLIST)
STOCK_RE = compile_names(STOCKS)
NOT_COMPANY_RE = re.compile("|".join(map(re.escape, NOT_COMPANY)) or r"(?!)", re.I)
MACRO_RE = re.compile("|".join(MACRO_PATTERNS), re.I)
# The Fed's own press releases always name the Fed, but many are about bank supervision or
# payment services. For them the Fed's name alone is not enough to count as macro news.
FED_PRESS_RE = re.compile(r"^Federal Reserve (Board|announces|issues|releases)\b", re.I)
FED_NAME_RE = re.compile(r"\bFederal Reserve\b|\bFed\b")


def tickers_in(title):
    title = NOT_COMPANY_RE.sub(" ", title)
    return [t for t, rx in WATCH_RE.items() if rx.search(title)]


def classify(title):
    """Returns (tickers, is_macro) for an original English headline."""
    hits = tickers_in(title)
    text = FED_NAME_RE.sub(" ", title) if FED_PRESS_RE.search(title) else title
    macro = bool(MACRO_RE.search(text))
    return hits, macro


# ------------------------------------------------------- company search
# Words that are not the company's own name ("Micron Technology, Inc." -> "Micron").
GENERIC_WORDS = set("""inc incorporated corp corporation co company ltd limited plc llc lp sa ag se nv
ab asa spa holding holdings group technology technologies tech platforms international class
a b c h r common stock shares adr ads""".split())
NUMBER_EXCHANGES = {"HK": "SEHK|HKEX|HKG|HKSE"}  # how headlines write "SEHK:3317"


def get_json(url):
    req = Request(url, headers={"User-Agent": "Mozilla/5.0"})
    with urlopen(req, timeout=TIMEOUT) as resp:
        return json.loads(resp.read().decode("utf-8"))


def find_companies(text):
    """Looks a name or stock number up; returns [{symbol, name, short, exch}], best first."""
    if re.fullmatch(r"0\d{4}", text):  # Hong Kong style 03317 -> 3317.HK
        text = f"{int(text):04d}.HK"
    data = get_json("https://query1.finance.yahoo.com/v1/finance/search"
                    f"?quotesCount=8&newsCount=0&q={quote(text)}")
    found = [{"symbol": x["symbol"], "name": x.get("longname") or x.get("shortname") or x["symbol"],
              "short": x.get("shortname") or "", "exch": x.get("exchDisp") or "", "type": x.get("quoteType")}
             for x in data.get("quotes", [])
             if x.get("symbol") and x.get("quoteType") in ("EQUITY", "ETF", "INDEX", "CRYPTOCURRENCY")]
    found.sort(key=lambda c: c["symbol"].upper() != text.upper())  # exact symbol first
    return found


LETTERS = {**dict(zip("абвгдезийклмнопрстуфыэ", "abvgdeziyklmnoprstufye")),
           "ё": "e", "ж": "zh", "х": "h", "ц": "ts", "ч": "ch", "ш": "sh", "щ": "sch",
           "ю": "yu", "я": "ya", "ъ": "", "ь": "",
           **dict(zip("աբգդեզէըթիլխծկհձղճմյնոպջռսվտրցւփքօֆ",
                      "abgdezeetilhtkhdgcmynopjrsvtrcupkof")),
           "ժ": "zh", "շ": "sh", "չ": "ch", "և": "ev"}


def find_foreign(typed):
    """A name typed in Russian or Armenian: by its sound (тесла -> tesla), then translated."""
    sound = "".join(LETTERS.get(c, c) for c in typed.lower().replace("ու", "u"))
    if sound.isascii():
        found = find_companies(sound)
        if found:
            return sound, found
    english = translate_text(typed, "en", source="auto").strip()
    return english, find_companies(english)


def core_name(name):
    words = re.sub(r"\.com\b", "", name, flags=re.I).replace(",", " ").split()
    if len(words) > 1 and words[0].lower() == "the":
        words = words[1:]
    while len(words) > 1 and (words[-1].lower().replace(".", "") in GENERIC_WORDS
                              or not re.search(r"\w", words[-1])):
        words.pop()
    return " ".join(words)


def company_terms(company, typed):
    """Names under which headlines mention the company."""
    symbol = company["symbol"]
    root = symbol.split(".")[0]
    name, short = core_name(company["name"]), core_name(company["short"])
    terms = [name]
    if short and re.search(rf"\b{re.escape(short)}\b", company["name"], re.I):
        terms.append(short)  # "XUNCE" for "Shenzhen Xunce Technology"
    first = name.split()[0]
    if re.search(r"[a-z][A-Z]|[A-Z]{2}[a-z]", first):
        terms.append(first)  # "JPMorgan" for "JPMorgan Chase"
    terms += WATCHLIST.get(symbol, [])
    if (len(typed) >= 3 and typed.isascii() and re.search(r"[A-Za-z]", typed)
            and typed.upper() not in (symbol.upper(), root.upper())):
        terms.append(typed)
    unique = {}
    for term in terms:
        unique.setdefault(term.lower(), term)
    return list(unique.values())


def mention_regex(terms, symbol):
    """Matches headlines that mention the company by name or by stock symbol."""
    parts = []
    for term in terms:  # the first letter must be a capital: "Target", not "target"
        first = "".join({term[0], term[0].upper()} if term != term.lower() else {term[0].upper()})
        parts.append(rf"(?<!\w)[{re.escape(first)}](?i:{re.escape(term[1:])})(?!\w)")
    root, _, suffix = symbol.partition(".")
    if root.isdigit():
        num = "0*" + root.lstrip("0")
        parts += [rf"\({num}\)", rf"(?<!\w){num}\.{re.escape(suffix)}(?!\w)"]
        if suffix in NUMBER_EXCHANGES:
            parts.append(rf"(?:{NUMBER_EXCHANGES[suffix]}):\s*{num}(?!\d)")
    elif len(root) >= 2:
        parts.append(rf"(?<![\w.]){re.escape(root)}(?!\w)")
    return re.compile("|".join(parts))


def google_news(terms, extra=""):
    query = "(" + " OR ".join(f'"{t}"' for t in terms) + ")" + extra
    _, items, error = fetch(("Google News", "google:" + query))
    return items, error


def search_company(typed, known=()):
    """Returns (info, items, errors) with the news of one company only."""
    errors, found = [], []
    try:
        if typed.isascii():
            found = find_companies(typed)
        else:
            typed, found = find_foreign(typed)
    except Exception as exc:
        errors.append(("Company search", f"{type(exc).__name__}: {exc}"))
    if found:
        best = found[0]
        terms = company_terms(best, typed)
        mention = mention_regex(terms, best["symbol"])
        # words like "stock" keep other meanings of names such as Apple or Target away
        batches = [google_news(terms, f" {ALL_SITES}")]
    else:
        best, terms = {"symbol": "", "name": typed, "exch": ""}, [typed]
        mention = re.compile(rf"(?<!\w){re.escape(typed)}(?!\w)", re.I)
        batches = [google_news(terms, f" {ALL_SITES}")]
    for _, error in batches:
        if error:
            errors.append(("Google News", error))
    items = [{k: v for k, v in it.items() if k != "tr"} for it in known]
    for batch, _ in batches:
        items += batch

    def about(found):
        return [it for it in found if mention.search(NOT_COMPANY_RE.sub(" ", it["title"]))
                and not NOT_NEWS_RE.search(it["title"])
                # a page called just by the company's name is not news
                and len(it["title"].split()) > len(best["name"].split()) + 1]

    items = [{**it, "source": site_of(it["source"])} for it in about(items) if site_of(it["source"])]
    other = not items
    if other:  # a company our sites never write about: better other sites than an empty page
        items = about(google_news(terms, " (stock OR shares OR company OR earnings)")[0])
    return {**best, "others": found[1:6], "other": other and bool(items)}, newest(items, MAX_FOUND), errors


# ------------------------------------------------------------ screener
YAHOO = "https://query1.finance.yahoo.com"
BAR = 900                # seconds between two prices of a chart
NOT_EVENT_RE = re.compile(NOT_EVENT, re.I)
RISE_RE = re.compile(RISE_WORDS, re.I)
FALL_RE = re.compile(r"\b(?:fell|falls?|falling|drop(?:s|ped)?|plunge[sd]?|sinks?|sank|slides?|slid|tumble[sd]?|slumps?|craters?|cratered)\b", re.I)
REASON_RE = re.compile(r"\b(?:as|after|on|amid|following|due to|thanks to)\b", re.I)
SAFE_COINS = {"BTC", "ETH", "SOL", "XRP", "ZEC", "BNB", "LTC"}  # tickers no company shares
LISTED_RE = re.compile(r"\((?:NASDAQ|NYSE|AMEX)[^:()]*:\s*([A-Z][A-Z.]{0,5})\)", re.I)
LOOKED = {}              # name in a headline -> ticker or None; saves repeated lookups
HK_NUMBER_RE = re.compile(r"\((0\d{4})\)")
RISER_RE = re.compile(rf"^((?:[A-Z0-9][\w.&'-]*\s+){{1,4}}?)(?:(?:shares?|stocks?|price|token|coin)\s+)?"
                      rf"(?:{RISE_WORDS})", re.I)
NOT_NAME_RE = re.compile(r"\b(?:oil|gold|silver|copper|gas|dollar|euro|yen|pound|bonds?|stocks?|shares?|futures|"
                         r"prices?|yields?|index|markets?|exports?|imports?|sales|profits?|why|how|what|the|crypto|"
                         r"kosdaq|nikkei|topix|sensex|nifty|crude|brent|wheat|corn|investors?)\b", re.I)
TAGGED = {}              # ticker -> its recent news; kept between updates, feeds are short


def symbols_of(it):
    """Tickers a headline is about."""
    title = NOT_COMPANY_RE.sub(" ", it["title"])
    found = it.get("sym", []) + [f"{int(x):04d}.HK" for x in HK_NUMBER_RE.findall(title)] + [x.upper().replace(".", "-") for x in LISTED_RE.findall(title)]
    found += tickers_in(title) + [s for s, rx in STOCK_RE.items() if rx.search(title)]
    found = list(dict.fromkeys(s for s in found if re.fullmatch(r"[A-Z0-9][A-Z0-9.-]*", s)))
    return found if len(found) <= 5 else []  # a long list is a market overview


def riser_name(title):
    """"Zcash rallies 31% as..." -> "Zcash"; "" when the headline is not about one company."""
    found = RISER_RE.match(title) if "%" in title else None
    name = found.group(1).strip() if found else ""
    general = NOT_NAME_RE.search(name) or US_RE.search(name) or any(rx.fullmatch(name) for rx in REGION_RE.values())
    return "" if general or not name[:1].isupper() else name


def look_up(name):
    """Ticker of a stock or cryptocurrency with this name, or None."""
    for company in find_companies(name)[:3]:
        full = re.sub(r" USD$", "", company["name"])
        if (company["type"] in ("EQUITY", "CRYPTOCURRENCY")
                and re.match(rf"{re.escape(name)}(?!\w)", full, re.I)):
            return company["symbol"]
    return None


def is_crypto(symbol):
    return symbol.endswith("-USD")


def drop_spikes(points):
    """Removes single wrong prices: a jump that is completely gone at the next price."""
    out = points[:1]
    for i in range(1, len(points) - 1):
        before, price, after = out[-1][1], points[i][1], points[i + 1][1]
        jump = price / before - 1
        if abs(jump) < 0.04 or abs(after / before - 1) > abs(jump) / 4:
            out.append(points[i])
    return out + points[1:][-1:]


def load_prices(symbols):
    """Prices of the last 5 days, before and after hours included: {symbol: (meta, [(time, price)])}."""
    def load(group):
        data = get_json(f"{YAHOO}/v7/finance/spark?symbols={quote(','.join(group))}"
                        "&interval=15m&range=5d&includePrePost=true")
        out = {}
        for one in data["spark"]["result"] or []:
            try:
                body = one["response"][0]
                closes = body["indicators"]["quote"][0]["close"]
                points = [(t, p) for t, p in zip(body["timestamp"], closes) if p]
                if points and body["meta"].get("instrumentType") in ("EQUITY", "CRYPTOCURRENCY"):
                    out[one["symbol"]] = body["meta"], drop_spikes(points)
            except (KeyError, IndexError, TypeError):  # no trades: skip this stock only
                pass
        return out

    groups = [symbols[i:i + 20] for i in range(0, len(symbols), 20)]
    prices, problem = {}, None
    with ThreadPoolExecutor(max_workers=3) as pool:
        for job in [pool.submit(load, group) for group in groups]:
            try:
                prices.update(job.result())
            except Exception as exc:
                problem = f"{type(exc).__name__}: {exc}"
    return prices, problem


def find_rise(meta, points):
    """The latest of the last two trading days with a rise of MIN_RISE percent, or None."""
    if meta.get("instrumentType") == "CRYPTOCURRENCY":  # trades day and night: the last 24 hours
        since = points[-1][0] - 86400
        base = [p for t, p in points if t <= since]
        rise = (points[-1][1] / base[-1] - 1) * 100 if base and time.time() - points[-1][0] < 7200 else 0
        return {"rise": rise, "ref": base[-1], "from": since, "to": None,
                "chart": [x for x in points if x[0] >= since - 43200]} if rise >= MIN_RISE else None
    periods = meta.get("tradingPeriods") or []
    if isinstance(periods, dict):
        periods = periods.get("regular") or []
    days = {(p["start"], p["end"]) for group in periods for p in (group if isinstance(group, list) else [group])}
    now = (meta.get("currentTradingPeriod") or {}).get("regular")
    if now:
        days.add((now["start"], now["end"]))
    days = sorted(days)
    last_time, checked = points[-1][0], 0
    for i in range(len(days) - 1, 0, -1):
        (before, closed), (_, end) = days[i - 1], days[i]
        if last_time < closed:   # this day has no prices yet
            continue
        latest = checked == 0
        checked += 1
        if checked > 2:
            break
        base = [p for t, p in points if before <= t < closed]
        day = [p for t, p in points if closed <= t and (latest or t < end)]
        if len(base) < 4 or len(day) < 4 or base[-1] < (1 if meta.get("currency") == "USD" else 0):
            continue             # hardly traded: the price says nothing
        rise = (day[-1] / base[-1] - 1) * 100
        if rise >= MIN_RISE:
            return {"rise": rise, "ref": base[-1], "from": closed,
                    "to": None if latest else end, "chart": [x for x in points if x[0] >= before]}
    return None


def add_reaction(it, chart):
    """Where the headline stands on the chart, and how the price moved around and after it."""
    when = it["date"].timestamp()
    at = next((i for i, (t, _) in enumerate(chart) if t + BAR > when), len(chart) - 1)
    # the press release is often a few minutes older than the headline about it
    base = max(at - 2, 0)
    price = chart[base][1]
    return {**it, "at": at, "jump": chart[min(at + 4, len(chart) - 1)][1] / price - 1,
            "since": (chart[-1][1] / price - 1) * 100 if at < len(chart) - 1 else None}


def find_movers(items):
    """Returns (movers, error); movers is None when no prices could be loaded."""
    now, lookups = datetime.now(timezone.utc), 0
    if len(LOOKED) > 500:
        LOOKED.clear()
    for it in items:
        if it["date"]:
            symbols = symbols_of(it)
            name = "" if symbols or now - it["date"] > timedelta(days=3) else riser_name(it["title"])
            if name and name not in LOOKED and lookups < 8:
                lookups += 1
                try:
                    LOOKED[name] = look_up(name)
                except Exception:  # the next update tries again
                    pass
            if name and LOOKED.get(name):
                symbols = [LOOKED[name]]
            for symbol in symbols:
                TAGGED.setdefault(symbol, []).append(it)
    for symbol in list(TAGGED):
        TAGGED[symbol] = newest([it for it in TAGGED[symbol] if now - it["date"] < timedelta(days=5)], 12)
        if not TAGGED[symbol]:
            del TAGGED[symbol]
    problem, gainers = None, []
    for group in ("day_gainers", "all_cryptocurrencies_us", "day_gainers_cryptocurrencies"):
        try:
            data = get_json(f"{YAHOO}/v1/finance/screener/predefined/saved?scrIds={group}&count=50")
            gainers += [q["symbol"] for q in data["finance"]["result"][0]["quotes"]
                        if not is_crypto(q["symbol"])
                        or (q.get("marketCap") or 0) >= CRYPTO_CAP and (q.get("regularMarketChangePercent") or 0) > 2
                        and not re.search(r"wrapped|staked|tokenized|bridged|BEP2|\b\w*(?:BTC|ETH)\b|USD\w* USD",
                                          q.get("shortName") or "", re.I)]
        except Exception as exc:
            problem = f"{type(exc).__name__}: {exc}"
    symbols = list(dict.fromkeys([*gainers, *WATCHLIST, *STOCKS, *TAGGED]))[:300]
    prices, failed = load_prices(symbols)
    if not prices:
        return None, failed or problem or "no prices"

    rising = []
    for symbol, (meta, points) in prices.items():
        rise = find_rise(meta, points)
        if rise:
            name, short, price = meta.get("longName") or symbol, meta.get("shortName") or "", points[-1][1]
            show, dec = symbol, min(meta.get("priceHint", 2), 2)
            if is_crypto(symbol):  # "HYPE32196-USD", "Hyperliquid USD" -> "HYPE", "Hyperliquid"
                show = re.sub(r"(?<=[A-Z])\d{4,}$", "", symbol[:-4])
                name = short = re.sub(r" USD$|\s*\(.*?\)", "", re.sub(r" USD$", "", short or name))
                dec = 2 if price >= 1 else 4 if price >= 0.01 else 8
            rising.append({**rise, "symbol": symbol, "show": show, "name": name, "short": short,
                           "price": price, "cur": meta.get("currency") or "", "dec": dec,
                           "zone": meta.get("gmtoffset") or 0})
    rising.sort(key=lambda m: m["rise"], reverse=True)

    # the news about all of them, eight names per question
    names = [(OTHER_NAMES.get(m["symbol"]) or company_terms({**m, "symbol": m["show"]}, ""))[0] for m in rising[:56]]
    asks = ["google:(" + " OR ".join(f'"{x}"' for x in names[i:i + 8]) + f") {ALL_SITES} when:3d"
            for i in range(0, len(names), 8)]
    pool_news = list(items)
    with ThreadPoolExecutor(max_workers=4) as pool:
        for _, found, _ in pool.map(lambda ask: fetch(("Google News", ask)), asks):
            for it in found:
                it["source"] = site_of(it["source"])
                if it["source"] and not is_small(it["title"]):
                    pool_news.append(it)

    def add_news(m):
        terms = OTHER_NAMES.get(m["symbol"]) or company_terms({**m, "symbol": m["show"]}, "")
        found = list(pool_news)
        # a coin's ticker may also be a company's (DASH): then only the full name counts
        mention = mention_regex(terms, "" if is_crypto(m["symbol"]) and m["show"] not in SAFE_COINS else m["show"])
        found = [it for it in found if mention.search(NOT_COMPANY_RE.sub(" ", it["title"]))] + TAGGED.get(m["symbol"], [])
        end = m["to"] or now.timestamp()
        found = [it for it in found if it["date"] and m["from"] <= it["date"].timestamp() <= end
                 and not NOT_EVENT_RE.search(it["title"])
                 and (RISE_RE.search(it["title"]) or not FALL_RE.search(it["title"]))]
        found = [add_reaction(it, m["chart"]) for it in newest(found, 50)]
        # the headline with the strongest rise around it is the likely reason
        def score(it):  # "X jumps after Y" names the reason, so it counts more than the timing
            rises = bool(RISE_RE.search(it["title"]))
            reason = rises and bool(REASON_RE.search(it["title"]))
            return it["jump"] + 0.02 * rises + m["rise"] / 100 * (0.25 * rises + 0.6 * reason)

        found.sort(key=score, reverse=True)
        m["news"] = sorted(found[:MOVER_NEWS], key=lambda it: it["date"])
        m["main"] = m["news"].index(found[0]) if found else 0
        return m

    with ThreadPoolExecutor(max_workers=6) as pool:
        movers = [m for m in pool.map(add_news, rising[:56]) if m["news"]]
    coins = [m for m in movers if is_crypto(m["symbol"])][:MAX_CRYPTO]
    movers = [m for m in movers if not is_crypto(m["symbol"])][:MAX_MOVERS - len(coins)] + coins
    movers.sort(key=lambda m: (m["to"] is None, m["rise"]), reverse=True)
    return movers, failed or problem


# ------------------------------------------------------- look of the page
FONTS = ('<link rel="preconnect" href="https://fonts.gstatic.com" crossorigin>'
         '<link rel="stylesheet" href="https://fonts.googleapis.com/css2?family=Manrope:wght@400..800'
         '&amp;family=Noto+Sans+Armenian:wght@400..800&amp;display=swap">')
STYLE = """:root{color-scheme:light;--bg:#fff;--ink:#14231a;--mut:#647068;--line:#e4eae4;--hot:#2b6a3f;--green:#85bb65;--pale:#e8f3e1;--on:#14231a;--edge:#c3d2c3;--press:#74ab54;--ring:#b4c4b6;--star:#8fae84;--off:#dfe6dc;--big:#3f8f2b;--axis:#9fb0a2;--calm:#8c9b90;--rise:#4f9a3a;--shade:rgba(20,50,30,.15)}
:root[data-theme=dark]{color-scheme:dark;--bg:#0f1712;--ink:#e6eee7;--mut:#9daba1;--line:#243029;--hot:#a3d384;--pale:#1f2e23;--edge:#3a4a3f;--press:#98cc79;--ring:#566a5b;--star:#7d9a73;--off:#334037;--big:#97d177;--axis:#5d6f62;--calm:#7f9085;--rise:#85bb65;--shade:rgba(0,0,0,.5)}
::selection{background:var(--green);color:var(--on)}
*{box-sizing:border-box;min-width:0}[hidden]{display:none!important}
html{-webkit-text-size-adjust:100%}
body{margin:0;background:var(--bg);color:var(--ink);font:16px/1.5 Manrope,'Noto Sans Armenian',system-ui,sans-serif;overflow-wrap:break-word}
a{color:inherit;text-decoration:none}button,input{font:inherit;color:inherit;background:none;border:0}button{cursor:pointer}
:focus-visible{outline:2px solid var(--hot);outline-offset:2px;border-radius:4px}
.in{max-width:1720px;margin:0 auto;padding-left:max(clamp(14px,4vw,64px),env(safe-area-inset-left));padding-right:max(clamp(14px,4vw,64px),env(safe-area-inset-right))}
form,.intro{max-width:760px}
/* as many columns as the window has room for */
#list,#fav,#mov{display:grid;grid-template-columns:repeat(auto-fill,minmax(min(100%,420px),1fr));column-gap:clamp(28px,3vw,56px)}
.day,.intro,.nofav{grid-column:1/-1}
.top{display:flex;flex-wrap:wrap;justify-content:space-between;align-items:center;gap:12px;padding-top:20px}
.brand::before{content:'';display:inline-block;width:13px;height:13px;margin-right:8px;background:var(--green);border-radius:0 60% 50% 60%}
.brand{font-weight:700;font-size:18px;letter-spacing:-.02em}
.lang{display:flex;gap:14px;font-size:14px;color:var(--mut)}
.lang button{padding:0;min-height:44px}#bell,#theme{display:flex;align-items:center;gap:6px;margin-right:6px}#bell[aria-pressed=true]{color:var(--ink);font-weight:600}#bell[aria-pressed=true] svg{fill:var(--green)}.lang button[data-l][aria-pressed=true]{color:var(--ink);font-weight:600;text-decoration:underline;text-decoration-color:var(--green);text-decoration-thickness:3px;text-underline-offset:6px}
h1{font-size:clamp(22px,1.2vw + 18px,34px);line-height:1.25;letter-spacing:-.02em;font-weight:600;margin:36px 0 16px}
.found h1{display:none}.found form{margin-top:24px}
form{display:flex;align-items:center;border:1px solid var(--edge);border-radius:12px;padding:4px}
form:focus-within{border-color:var(--hot)}
#q{flex:1;padding:0 16px;min-height:48px;outline:0}
#q::placeholder{color:var(--mut);opacity:1}
#go{padding:0 20px;min-height:46px;font-weight:600;background:var(--green);color:var(--on);border-radius:9px}#go:hover{background:var(--press)}#go:disabled{background:var(--pale);color:var(--ink)}
.bar{display:flex;gap:4px 6px;flex-wrap:wrap;padding-top:12px;margin-left:-12px;font-size:14px}
.f{display:flex;align-items:center;min-height:40px;padding:0 12px;border-radius:9px;color:var(--mut)}
.back{display:inline-flex;align-items:center;gap:6px;min-height:44px;margin-top:10px;color:var(--mut);font-size:14px}.back:hover{color:var(--ink)}
.co{padding:4px 0 8px}.co b{display:block;font-size:24px;line-height:1.25;letter-spacing:-.02em;font-weight:600}
.co span,.oth{color:var(--mut);font-size:14px}
.oth{display:flex;gap:2px 16px;flex-wrap:wrap}.chip{color:var(--ink);padding:5px 0;text-decoration:underline;text-decoration-color:var(--line);text-underline-offset:4px}.chip:hover{text-decoration-color:var(--ink)}
.news{list-style:none;margin:0;padding:0}
.day{font-size:15px;font-weight:700;color:var(--hot);padding:28px 0 10px;border-bottom:2px solid var(--green)}
.item{display:grid;grid-template-columns:36px 56px minmax(0,1fr);padding:14px 0;border-bottom:1px solid var(--line)}
.t{color:var(--mut);font-size:13px;line-height:24px;font-variant-numeric:tabular-nums}
.item a{line-height:24px;font-weight:500;display:block}.item a:hover{color:var(--hot);text-decoration:underline;text-decoration-color:var(--green);text-decoration-thickness:2px;text-underline-offset:3px}.item a:visited{color:var(--mut)}
.orig{display:none}
.dot{width:40px;height:44px;margin:-10px 0 -10px -10px;padding:0;display:grid;place-items:center}
.dot::before{content:'';width:18px;height:18px;border:2px solid var(--ring);border-radius:50%}
.dot:hover::before{border-color:var(--hot)}
.dot[aria-pressed=true]::before{background:var(--green);border-color:var(--green);box-shadow:inset 0 0 0 3px var(--bg)}
#v{gap:7px}.tabs .f{color:var(--ink);font-size:15px;font-weight:600}.tabs .f:hover{background:var(--pale)}.tabs .f[aria-pressed=true]{background:var(--green);color:var(--on)}.menu{position:relative}
#lands,#stars{gap:9px}#lands::after,#stars::after{content:'';width:7px;height:7px;border:solid currentColor;border-width:0 2px 2px 0;transform:translateY(-2px) rotate(45deg)}
#lands[aria-expanded=true]::after,#stars[aria-expanded=true]::after{transform:translateY(2px) rotate(225deg)}
#landlist,#starlist{position:absolute;z-index:5;top:calc(100% + 6px);right:0;min-width:max(100%,190px);padding:6px;background:var(--bg);border:1px solid var(--edge);border-radius:12px;box-shadow:0 10px 28px var(--shade)}
#landlist .f,#starlist .f{width:100%;min-height:44px}
@media(min-width:561px){#landlist,#starlist{right:auto;left:0}}
#fav .t,#mov .t{white-space:pre-line}#fav{margin-top:18px;border-top:2px solid var(--green)}
.meta{display:flex;flex-wrap:wrap;gap:4px 10px;align-items:center;margin-top:4px;font-size:13px;color:var(--mut)}
.st{color:var(--star);letter-spacing:1px;font-size:14px;line-height:1.4;white-space:nowrap}.st i{color:var(--off);font-style:normal}.st.hot{color:var(--big)}
#starlist .st{font-size:16px}#starlist .f{white-space:nowrap;text-align:left}#starlist .f[aria-pressed=true] .st{color:var(--on)}
#say{position:fixed;z-index:9;left:50%;bottom:max(20px,env(safe-area-inset-bottom));transform:translateX(-50%);width:max-content;max-width:min(92vw,460px);padding:14px 18px;background:var(--bg);border:2px solid var(--green);border-radius:12px;box-shadow:0 10px 28px var(--shade);font-size:15px;cursor:pointer}#say{white-space:pre-line}#say a{font-weight:600}
.tk,.mc{color:var(--hot);background:var(--pale);border-radius:6px;padding:1px 8px;font-weight:600}
.intro{color:var(--mut);font-size:14px;margin:20px 0 0}
.mv{display:flex;flex-direction:column;padding:26px 0 6px;border-bottom:2px solid var(--green)}.mv .item:last-child{border:0}
.mh{display:flex;justify-content:space-between;gap:16px;align-items:baseline}.mh b{font-size:19px;letter-spacing:-.01em;margin-right:8px}.mh .nm{color:var(--mut);font-size:14px}
.up{font-size:19px;font-weight:700;color:var(--hot);white-space:nowrap;text-align:right}.up small{display:block;font-size:13px;font-weight:500;color:var(--mut)}
.ch{position:relative;height:clamp(170px,24vh,240px);margin:8px 0 4px;touch-action:pan-y}.ch svg{display:block;width:100%;height:100%;overflow:visible}
.ch text{font-size:12px;fill:var(--mut);font-variant-numeric:tabular-nums}.ch .n{font-weight:700;fill:var(--hot);text-anchor:middle}.ch .n.on{fill:var(--on)}
.tip{position:absolute;top:0;z-index:2;pointer-events:none;max-width:240px;padding:6px 10px;font-size:13px;line-height:1.4;background:var(--bg);border:1px solid var(--edge);border-radius:9px;box-shadow:0 6px 18px var(--shade)}.tip b{display:block}
.no{display:inline-grid;place-items:center;width:20px;height:20px;border-radius:50%;border:1.5px solid var(--hot);color:var(--hot);font-size:12px;font-weight:700}.no.on{background:var(--green);border-color:var(--green);color:var(--on)}
.since{color:var(--hot);font-weight:600}
#none,.nofav{padding:36px 0;color:var(--mut)}
.err{padding-top:20px;color:var(--mut);font-size:13px}.err summary{cursor:pointer}
.sub{padding:28px 0 40px;color:var(--mut);font-size:13px}
@media(max-width:560px){#bell span,#theme span{display:none}#bell,#theme{min-width:32px;justify-content:center;margin-right:0}.tabs{gap:4px 2px;margin-left:-9px}.tabs .f{padding:0 9px;font-size:14px}.item{grid-template-columns:34px 46px minmax(0,1fr)}h1{margin-top:24px}}
"""


# Page texts. The page has a switch between the translation language and English.
UI = {
    "en": {"name": "English", "title": "Market News", "all": "All", "crypto": "Crypto", "mov": "Screener", "movintro": "Stocks and crypto that rose more than 3% in a day and had news. The line turns green at the most likely news.",
           "othersites": "The 9 chosen sites have no news about this company, so these are from other sites.", "stars": "Stars", "starsall": "All news", "nostars": "No news with this many stars now.", "dark": "Dark", "light": "Light", "bell": "Notifications", "bellon": "Notifications are on. News with 4 and 5 stars will appear here while the site is open in the browser.", "belloff": "Notifications are off.", "bellno": "The browser blocks notifications for this site. Allow them in the browser settings. Until then important news will appear on the page itself.", "loadmov": "Loading the prices, this takes about a minute...", "nomov": "No such news right now.", "since": "since the news", "close": "previous close", "ago": "24 hours ago", "h24": "24 h", "lands": "Countries", "us": "USA", "cn": "China", "kr": "Korea",
           "eu": "Europe", "updated": "Updated",
           "count": "headlines", "refresh": "page refreshes every 5 min",
           "ph": "Company or number (e.g. Xunce, 3317, NVDA)", "badge": "Fed & macro", "failed": "Feeds that failed",
           "go": "Search", "wait": "Searching...", "back": "All news", "today": "Today", "fav": "Favorites", "mark": "Add to favorites",
           "nofav": "Nothing here yet. Press the circle next to a headline to keep it here.", "yday": "Yesterday",
           "others": "Other matches:", "none": "No news found.",
           "hint": "Not in the current list. Press Search to look for this company's news."},
    "ru": {"name": "Русский", "title": "Новости рынков", "all": "Все", "crypto": "Крипто", "mov": "Скринер", "movintro": "Акции и криптовалюты, которые выросли за день больше чем на 3% и по которым вышли новости. Линия становится зелёной с самой вероятной новости.",
           "othersites": "На 9 выбранных сайтах нет новостей об этой компании, поэтому показаны другие источники.", "stars": "Звёзды", "starsall": "Все новости", "nostars": "Сейчас нет новостей с таким числом звёзд.", "dark": "Тёмный фон", "light": "Светлый фон", "bell": "Уведомления", "bellon": "Уведомления включены. Новости с 4 и 5 звёздами будут приходить, пока сайт открыт в браузере.", "belloff": "Уведомления выключены.", "bellno": "Браузер блокирует уведомления для этого сайта. Разрешите их в настройках браузера. А пока важные новости будут появляться на самой странице.", "loadmov": "Цены загружаются, это займёт около минуты...", "nomov": "Сейчас таких новостей нет.", "since": "после новости", "close": "прошлое закрытие", "ago": "24 часа назад", "h24": "24 ч", "lands": "Страны", "us": "США", "cn": "Китай", "kr": "Корея",
           "eu": "Европа", "updated": "Обновлено",
           "count": "новостей", "refresh": "страница обновляется каждые 5 мин",
           "ph": "Компания или номер (например: Xunce, 3317, NVDA)", "badge": "ФРС и макро", "failed": "Не загрузились источники",
           "go": "Найти", "wait": "Ищу...", "back": "Все новости", "today": "Сегодня", "fav": "Избранное", "mark": "Добавить в избранное",
           "nofav": "Пока пусто. Нажмите кружок рядом с новостью, и она появится здесь.", "yday": "Вчера",
           "others": "Другие совпадения:", "none": "Новостей не найдено.",
           "hint": "В текущем списке нет. Нажмите «Найти», чтобы найти новости этой компании."},
    "hy": {"name": "Հայերեն", "title": "Շուկայի նորություններ", "all": "Բոլորը", "crypto": "Կրիպտո", "mov": "Սքրիներ", "movintro": "Բաժնետոմսեր և կրիպտո, որոնք մեկ օրում աճել են 3%-ից ավելի և նորություն ունեն։ Գիծը կանաչում է ամենահավանական նորության պահից։",
           "othersites": "Ընտրված 9 կայքում այս ընկերության մասին նորություն չկա, դրա համար ցույց ենք տալիս այլ աղբյուրներից։", "stars": "Աստղեր", "starsall": "Բոլոր նորությունները", "nostars": "Հիմա այսքան աստղով նորություն չկա։", "dark": "Մուգ ֆոն", "light": "Բաց ֆոն", "bell": "Ծանուցումներ", "bellon": "Ծանուցումները միացված են։ 4 և 5 աստղանի նորությունները կգան, քանի դեռ կայքը բաց է բրաուզերում։", "belloff": "Ծանուցումներն անջատված են։", "bellno": "Բրաուզերն արգելում է այս կայքի ծանուցումները։ Թույլատրիր դրանք բրաուզերի կարգավորումներում։ Մինչ այդ կարևոր նորությունները կհայտնվեն հենց էջի վրա։", "loadmov": "Գները բեռնվում են, մոտ մեկ րոպե սպասիր...", "nomov": "Հիմա այդպիսի նորություն չկա։", "since": "նորությունից հետո", "close": "նախորդ փակումը", "ago": "24 ժամ առաջ", "h24": "24 ժամ", "lands": "Երկրներ", "us": "ԱՄՆ", "cn": "Չինաստան",
           "kr": "Կորեա", "eu": "Եվրոպա", "updated": "Թարմացվել է",
           "count": "նորություն", "refresh": "էջը թարմանում է 5 րոպեն մեկ",
           "ph": "Ընկերություն կամ համար (օր.՝ Xunce, 3317, NVDA)", "badge": "Fed և մակրո", "failed": "Չբեռնված աղբյուրներ",
           "go": "Գտնել", "wait": "Փնտրում եմ...", "back": "Բոլոր նորությունները", "today": "Այսօր", "fav": "Ընտրվածներ", "mark": "Ավելացնել ընտրվածներին",
           "nofav": "Դեռ դատարկ է։ Սեղմիր նորության դիմացի կլորակը, և այն կհայտնվի այստեղ։", "yday": "Երեկ",
           "others": "Այլ համընկնումներ՝", "none": "Նորություն չգտնվեց։",
           "hint": "Այս ցուցակում չկա։ Սեղմիր «Գտնել»՝ այդ ընկերության նորությունները փնտրելու համար։"},
}


def page_langs(lang):
    """Languages on the switch; the opening language and English are always there."""
    return list(dict.fromkeys([*PAGE_LANGS, lang or "en", "en"]))


def show_date(date):
    if not date:
        return "--"
    date = date.astimezone()
    return date.strftime("%d.%m %H:%M" if date.year == datetime.now().year else "%d.%m.%Y")


def stamp(date):
    """Lets the page show the time in the visitor's own time zone."""
    return f' data-ts="{int(date.timestamp() * 1000)}"' if date else ""


def search_header(info, typed, lang, ui):
    """The company found, other companies with a similar name or number, and the way back."""
    def esc(text):
        return html.escape(text, quote=True)
    where = " &middot; ".join(esc(x) for x in (info["symbol"], info["exch"]) if x)
    others = "".join(
        f'<a class="chip" href="/search?q={quote(c["symbol"])}&amp;l={quote(lang)}">'
        f'{esc(c["name"])} ({esc(c["symbol"])})</a>' for c in info["others"])
    if others:
        others = f'<div class="oth"><span data-i="others">{ui["others"]}</span> {others}</div>'
    return (f'<a class="back" href="/">&larr; <span data-i="back">{ui["back"]}</span></a>'
            f'<div class="co"><b>{esc(info["name"])}</b> <span>{where}</span></div>{others}'
            + (f'<p class="intro" data-i="othersites">{ui["othersites"]}</p>' if info.get("other") else ""))


CURRENCY = {"USD": "$", "EUR": "\u20ac", "GBP": "\u00a3", "KRW": "\u20a9", "HKD": "HK$", "GBp": "p "}


def news_row(it, lang, ui, places="", extra=""):
    hits, macro = classify(it["title"])
    badges = "".join(f'<span class="tk">{html.escape(t)}</span>' for t in hits)
    n = it.get("stars", 0)
    stars = (f'<span class="st{" hot" if n >= ALERT_STARS else ""}" role="img" aria-label="{n} / 5" title="{n} / 5">'
             f'{"★" * n}<i>{"★" * (5 - n)}</i></span>') if n else ""
    if macro:
        badges += '<span class="mc" data-i="badge">' + ui["badge"] + "</span>"
    trs = {c: v for c, v in it.get("tr", {}).items() if v and v != it["title"]}
    shown = trs.get(lang, it["title"])
    attrs = "".join(f' data-t-{html.escape(c, quote=True)}="{html.escape(v, quote=True)}"'
                    for c, v in trs.items())
    hidden = " hidden" if shown == it["title"] else ""
    orig = f'<div class="orig"{hidden}>{html.escape(it["title"])}</div>' if trs else ""
    return (f'<li class="item" data-n="{n}" data-r="{" ".join(sorted(it.get("r", ())))}">'
            f'<span class="t"{stamp(it["date"])}{" data-day" if extra else ""}>{show_date(it["date"])}</span><div>'
            f'<a href="{html.escape(it["link"], quote=True)}" target="_blank" rel="noopener"{attrs}>'
            f'{html.escape(shown)}</a>{orig}<div class="meta">{stars}{extra if extra else ""}'
            f'<span class="s">{html.escape(it["source"])}</span>{places}{badges if not extra else ""}</div></div></li>')


def mover_card(m, lang, ui):
    """One stock of the screener: the rise, the chart, the numbered headlines."""
    money = CURRENCY.get(m["cur"], m["cur"] + " ")
    chart, days = m["chart"], []
    for i, (t, _) in enumerate(chart):  # where each calendar day of the exchange begins
        day = datetime.fromtimestamp(t + m["zone"], timezone.utc).strftime("%d.%m")
        if not days or days[-1][1] != day:
            days.append([i, day])
    start = chart[0][0]
    data = {"s": start, "t": [(t - start) // 60 for t, _ in chart], "p": [float(f"{p:.6g}") for _, p in chart],
            "ref": m["ref"], "days": days, "n": [it["at"] for it in m["news"]], "main": m["main"],
            "cur": money, "dec": m["dec"], "coin": is_crypto(m["symbol"])}
    rows = ""
    for i, it in enumerate(m["news"]):
        mark = f'<span class="no{" on" if i == m["main"] else ""}">{i + 1}</span>'
        if it["since"] is not None and it["since"] >= 0.1:
            mark += f'<span class="since">+{it["since"]:.1f}% <span data-i="since">{ui["since"]}</span></span>'
        rows += news_row(it, lang, ui, extra=mark)
    day = f'<span data-i="h24">{ui["h24"]}</span>' if data["coin"] else datetime.fromtimestamp((m["to"] or chart[-1][0]) + m["zone"], timezone.utc).strftime("%d.%m")
    return (f'<article class="mv"><div class="mh"><div><b>{html.escape(m["show"])}</b>'
            f'<span class="nm">{html.escape(m["name"])}</span></div>'
            f'<div class="up">+{m["rise"]:.1f}%<small>{html.escape(money)}{m["price"]:,.{m["dec"]}f} &middot; {day}</small></div></div>'
            f'<div class="ch" data-c="{html.escape(json.dumps(data, separators=(",", ":")), quote=True)}"></div>'
            f'<ul class="news">{rows}</ul></article>')


def render(items, errors, lang=None, search=None, typed="", movers=(), loading=False):
    """The news page, or with `search` (company info) the page of one company."""
    lang = lang or "en"
    # a language without its own page texts gets the English ones
    texts = {c: UI.get(c, {**UI["en"], "name": c.upper()}) for c in page_langs(lang)}
    ui = {k: html.escape(v) for k, v in texts[lang].items()}
    buttons = "".join(
        f'<button type="button" data-l="{html.escape(c, quote=True)}">{html.escape(v["name"])}</button>'
        for c, v in texts.items()) if len(texts) > 1 else ""
    ui_json = json.dumps(texts, ensure_ascii=False).replace("<", "\\u003c")
    rows = []
    for it in items:
        places = "" if search else "".join(
            f'<span data-i="{c}">{ui[c]}</span>' for c in ("us", "cn", "kr", "eu", "crypto") if c in it.get("r", ()))
        rows.append(news_row(it, lang, ui, places))
    no_cards = "loadmov" if loading else "nomov"
    cards = "".join(mover_card(m, lang, ui) for m in movers)
    err = "".join(f"<li>{html.escape(s)}: {html.escape(e)}</li>" for s, e in errors)
    err_block = f'<details class="err"><summary><span data-i="failed">{ui["failed"]}</span> ({len(errors)})</summary><ul>{err}</ul></details>' if errors else ""
    header = search_header(search, typed, lang, ui) if search else ""
    star_menu = "" if search else (
        f'<div class="menu"><button type="button" class="f" id="stars" aria-expanded="false" aria-controls="starlist"><span data-i="stars">{ui["stars"]}</span></button>'
        f'<div id="starlist" class="drop" hidden><button type="button" class="f" data-min="0" data-i="starsall">{ui["starsall"]}</button>'
        + "".join(f'<button type="button" class="f" data-min="{k}"><span class="st hot">{"★" * k}</span>{"" if k == 5 else " +"}</button>' for k in (3, 4, 5))
        + "</div></div>\n")
    empty = "none" if search else "hint"
    updated = datetime.now().strftime("%d.%m.%Y %H:%M")
    return f"""<!doctype html>
<html lang="{html.escape(lang, quote=True)}"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<meta http-equiv="refresh" content="{20 if loading else 300}">
<meta name="theme-color" content="#ffffff">
<title>{ui["title"]}</title>
<script>try{{if(localStorage.getItem('mn_theme')==='dark')document.documentElement.dataset.theme='dark'}}catch(e){{}}</script>
{FONTS}<style>{STYLE}</style></head><body{' class="found"' if search else ""}>
<header><div class="in">
<div class="top"><a class="brand" href="/">manchmake</a><div class="lang"><button type="button" id="theme" title="{ui["dark"]}"><svg viewBox="0 0 24 24" width="18" height="18" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d=""/></svg><span data-i="dark">{ui["dark"]}</span></button><button type="button" id="bell" aria-pressed="false" title="{ui["bell"]}"><svg viewBox="0 0 24 24" width="18" height="18" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M6 9a6 6 0 0 1 12 0c0 6 2.5 7 2.5 7h-17S6 15 6 9M10 20a2.2 2.2 0 0 0 4 0"/></svg><span data-i="bell">{ui["bell"]}</span></button>{buttons}</div></div>
<h1 data-i="title">{ui["title"]}</h1>
<form id="s"><input id="q" type="search" maxlength="80" autocomplete="off" value="{html.escape(typed, quote=True)}" placeholder="{ui["ph"]}" aria-label="{ui["ph"]}"><button id="go" data-i="go">{ui["go"]}</button></form>
</div></header>
<main class="in">
<div class="bar tabs">
<button type="button" class="f" data-tab="all" data-i="all">{ui["all"]}</button>
<button type="button" class="f" data-tab="mov" data-i="mov">{ui["mov"]}</button>
<button type="button" class="f" data-tab="crypto" data-i="crypto">{ui["crypto"]}</button>
<button type="button" class="f" data-tab="fav" id="v"><span data-i="fav">{ui["fav"]}</span><b id="vn"></b></button>
<div class="menu">
<button type="button" class="f" id="lands" aria-expanded="false" aria-controls="landlist"><span data-i="lands">{ui["lands"]}</span></button>
<div id="landlist" hidden>
<button type="button" class="f" data-tab="us" data-i="us">{ui["us"]}</button>
<button type="button" class="f" data-tab="cn" data-i="cn">{ui["cn"]}</button>
<button type="button" class="f" data-tab="kr" data-i="kr">{ui["kr"]}</button>
<button type="button" class="f" data-tab="eu" data-i="eu">{ui["eu"]}</button>
</div></div>
{star_menu}</div>
<div id="feed">
{header}
<ul class="news" id="list">{''.join(rows)}</ul>
<div id="none" data-i="{empty}" hidden>{ui[empty]}</div>
</div>
<ul class="news" id="fav" hidden></ul>
<section id="mov" hidden><p class="intro" data-i="movintro">{ui["movintro"]}</p>{cards or f'<div class="nofav" data-i="{no_cards}">{ui[no_cards]}</div>'}</section>
{err_block}
<div class="sub"><span data-i="updated">{ui["updated"]}</span> <span{stamp(datetime.now(timezone.utc))} data-full>{updated}</span> &middot; {len(items)} <span data-i="count">{ui["count"]}</span> &middot; <span data-i="refresh">{ui["refresh"]}</span></div>
</main>
<div id="say" role="status" hidden></div>
<script>
let tab='all',least=0,timer,busy=false,pause=0;
const SEARCH={'true' if search else 'false'},q=document.getElementById('q'),li=[...document.querySelectorAll('#list li')],rows=[...document.querySelectorAll('#list li,#mov .item')];
// a heading before the first headline of each day, in the visitor's own time zone
const days=[];
li.forEach(e=>{{
  const ts=e.querySelector('.t').dataset.ts,d=ts?new Date(+ts):null,k=d?d.toDateString():'';
  if(!days.length||days[days.length-1].k!==k){{
    const h=document.createElement('li');h.className='day';e.before(h);days.push({{k,d,h,items:[]}});
  }}
  days[days.length-1].items.push(e);
}});
// browsers often have no Armenian month names of their own
const HY='հունվարի փետրվարի մարտի ապրիլի մայիսի հունիսի հուլիսի օգոստոսի սեպտեմբերի հոկտեմբերի նոյեմբերի դեկտեմբերի'.split(' ');
function nameDays(l){{
  const now=new Date(),y=new Date(now.getFullYear(),now.getMonth(),now.getDate()-1);
  days.forEach(({{k,d,h}})=>{{
    if(!d){{h.textContent='\u2014';return}}
    const o={{day:'numeric',month:'long'}};if(d.getFullYear()!==now.getFullYear())o.year='numeric';
    h.textContent=k===now.toDateString()?UI[l].today:k===y.toDateString()?UI[l].yday:l==='hy'?d.getDate()+' '+HY[d.getMonth()]+(o.year?', '+d.getFullYear():''):d.toLocaleDateString(l==='en'?'en-US':l,o);
  }});
}}
// remember the typed text, because the page reloads itself every 5 minutes
if(!SEARCH)try{{q.value=sessionStorage.getItem('q')||''}}catch(e){{}}
function f(){{
  const none=document.getElementById('none');
  if(SEARCH){{none.hidden=li.length>0;return}}
  const s=q.value.trim().toLowerCase();
  li.forEach(e=>{{
    const here=(tab==='all'||e.dataset.r.split(' ').includes(tab))&&+e.dataset.n>=least;
    e.style.display=(here&&e.textContent.toLowerCase().includes(s))?'':'none';
  }});
  days.forEach(x=>{{x.h.hidden=x.items.every(e=>e.style.display==='none')}});
  none.hidden=li.some(e=>e.style.display!=='none');none.dataset.i=s?'hint':least?'nostars':'none';none.textContent=UI[document.documentElement.lang][none.dataset.i];
  try{{sessionStorage.setItem('q',q.value)}}catch(e){{}}
}}
q.addEventListener('input',()=>{{if((favOn||tab==='mov')&&!SEARCH)showTab('all')}});
q.oninput=f;
document.querySelectorAll('[data-ts]').forEach(e=>{{
  const d=new Date(+e.dataset.ts),p=x=>String(x).padStart(2,'0');
  const day=p(d.getDate())+'.'+p(d.getMonth()+1),hm=p(d.getHours())+':'+p(d.getMinutes()),y=d.getFullYear();
  e.textContent='full' in e.dataset?day+'.'+y+' '+hm:'day' in e.dataset?day+'\\n'+hm:hm;
}});
// favorites: kept in this browser, with the headline itself, so they stay after the news leaves the feed
const tabs=[...document.querySelectorAll('[data-tab]')],favList=document.getElementById('fav'),feed=document.getElementById('feed');
let favOn=false,favs={{}};
function loadFavs(){{try{{favs=JSON.parse(localStorage.getItem('mn_favs'))||{{}}}}catch(e){{}}}}
function saveFavs(){{try{{localStorage.setItem('mn_favs',JSON.stringify(favs))}}catch(e){{}}}}
function dot(item){{
  const b=document.createElement('button');b.type='button';b.className='dot';b._u=item.u;
  b.onclick=()=>{{loadFavs();if(favs[item.u])delete favs[item.u];else favs[item.u]=item;saveFavs();paintDots()}};
  return b;
}}
function paintDots(){{
  const t=UI[document.documentElement.lang],n=Object.keys(favs).length;
  document.querySelectorAll('.dot').forEach(b=>{{b.setAttribute('aria-pressed',!!favs[b._u]);b.setAttribute('aria-label',t.mark);b.title=t.mark}});
  document.getElementById('vn').textContent=n||'';
}}
function drawFavs(){{
  const l=document.documentElement.lang,p=x=>String(x).padStart(2,'0');
  const all=Object.values(favs).filter(x=>/^https?:/.test(x.u)).sort((a,b)=>b.d-a.d);
  favList.replaceChildren(...all.map(x=>{{
    const r=document.createElement('li'),mk=(tag,cls,text)=>{{const e=document.createElement(tag);e.className=cls;e.textContent=text;return e}};
    r.className='item';
    const d=new Date(x.d),a=mk('a','',(x.t||{{}})[l]||x.e),box=document.createElement('div'),meta=mk('div','meta','');
    a.href=x.u;a.target='_blank';a.rel='noopener';if(a.textContent!==x.e)a.title=x.e;
    if(x.n){{const st=mk('span','st'+(x.n>3?' hot':''),'\u2605'.repeat(x.n)),i=document.createElement('i');i.textContent='\u2605'.repeat(5-x.n);st.append(i);st.setAttribute('role','img');st.setAttribute('aria-label',x.n+' / 5');meta.append(st)}}meta.append(mk('span','s',x.s));box.append(a,meta);
    r.append(dot(x),mk('span','t',x.d?p(d.getDate())+'.'+p(d.getMonth()+1)+'\\n'+p(d.getHours())+':'+p(d.getMinutes()):''),box);
    return r;
  }}));
  if(!all.length){{const e=document.createElement('li');e.className='nofav';e.textContent=UI[l].nofav;favList.append(e)}}
  paintDots();
}}
// screener charts: the price, the previous close, and a numbered mark where each headline came out
const mov=document.getElementById('mov');
function drawCharts(){{mov.querySelectorAll('.ch').forEach(drawChart)}}
function drawChart(box){{
  const c=box._c||(box._c=JSON.parse(box.dataset.c)),T=UI[document.documentElement.lang],W=box.clientWidth,H=box.clientHeight,last=c.p.length-1;
  if(!W)return;
  const NS='http://www.w3.org/2000/svg',svg=document.createElementNS(NS,'svg'),mk=(tag,at,text)=>{{const e=document.createElementNS(NS,tag);for(const k in at)/^var/.test(at[k])?e.style[k]=at[k]:e.setAttribute(k,at[k]);if(text!=null)e.textContent=text;svg.append(e);return e}};
  const money=v=>c.cur+v.toLocaleString('en-US',{{minimumFractionDigits:c.dec,maximumFractionDigits:c.dec}}),pct=v=>(v>=c.ref?'+':'\u2212')+Math.abs((v/c.ref-1)*100).toFixed(1)+'%';
  const X=i=>5+i/last*(W-10);
  // marks closer than their own width go to separate rows
  const spots=c.n.map(i=>Math.min(Math.max(X(i),11),W-11)),row=[];
  spots.forEach((x,i)=>{{let r=0;while(spots.some((y,j)=>j<i&&row[j]===r&&Math.abs(y-x)<24))r++;row.push(r)}});
  const top=26+24*Math.max(...row),bottom=H-24,lo=Math.min(c.ref,...c.p),hi=Math.max(c.ref,...c.p),Y=v=>bottom-20-(v-lo)/(hi-lo||1)*(bottom-top-26);
  const path=(a,b)=>{{let d='';for(let i=a;i<=b;i++)d+=(i>a?'L':'M')+X(i).toFixed(1)+' '+Y(c.p[i]).toFixed(1);return d}};
  svg.setAttribute('role','img');svg.setAttribute('aria-label',money(c.p[last])+', '+pct(c.p[last]));
  c.days.forEach(([i,day],k)=>{{
    if(i)mk('line',{{x1:X(i),x2:X(i),y1:top,y2:bottom,stroke:'var(--line)'}});
    const next=k+1<c.days.length?X(c.days[k+1][0]):W;if(next-X(i)>40)mk('text',{{x:X(i)+(i?4:0),y:H-6}},day);
  }});
  mk('line',{{x1:0,x2:W,y1:Y(c.ref),y2:Y(c.ref),stroke:'var(--axis)','stroke-dasharray':'3 4'}});
  const from=c.n[c.main],line={{fill:'none','stroke-width':2,'stroke-linejoin':'round','stroke-linecap':'round'}};
  mk('path',{{...line,d:path(0,from),stroke:'var(--calm)'}});mk('path',{{...line,d:path(from,last),stroke:'var(--rise)'}});
  // the name of the dashed line goes where the price does not cross it
  const name=mk('text',{{stroke:'var(--bg)','stroke-width':4,'paint-order':'stroke'}},(c.coin?T.ago:T.close)+' '+money(c.ref));
  box.replaceChildren(svg);const long=name.getComputedTextLength()+8,y0=Y(c.ref);
  const free=([right,dy])=>c.p.every((p,i)=>(right?X(i)<W-long:X(i)>long)||Y(p)<y0+dy-14||Y(p)>y0+dy+4)&&y0+dy<bottom+2;
  const [right,dy]=[[1,-6],[0,-6],[1,15],[0,15]].find(free)||[0,15];
  name.setAttribute('x',right?W-2:2);name.setAttribute('y',y0+dy);name.setAttribute('text-anchor',right?'end':'start');
  c.n.forEach((i,k)=>{{
    const on=k===c.main,x=spots[k],y=11+24*row[k];
    mk('line',{{x1:x,x2:X(i),y1:y+10,y2:Y(c.p[i]),stroke:on?'var(--rise)':'var(--axis)'}});
    mk('circle',{{cx:X(i),cy:Y(c.p[i]),r:4,fill:on?'var(--rise)':'var(--calm)',stroke:'var(--bg)','stroke-width':2}});
    mk('circle',{{cx:x,cy:y,r:10,fill:on?'var(--green)':'var(--bg)',stroke:on?'var(--green)':'var(--hot)','stroke-width':1.5}});
    mk('text',{{x,y:y+4.5,class:'n'+(on?' on':'')}},k+1);
  }});
  const cross=mk('line',{{y1:top,y2:bottom,stroke:'var(--ink)','stroke-width':1,visibility:'hidden'}}),spot=mk('circle',{{r:4,fill:'var(--ink)',stroke:'var(--bg)','stroke-width':2,visibility:'hidden'}});
  const tip=document.createElement('div');tip.className='tip';tip.hidden=true;box.replaceChildren(svg,tip);
  const heads=[...box.nextElementSibling.querySelectorAll('.item a')];
  const show=e=>{{
    const i=Math.max(0,Math.min(last,Math.round((e.clientX-box.getBoundingClientRect().left-5)/(W-10)*last)));
    const d=new Date((c.s+c.t[i]*60)*1000),p=x=>String(x).padStart(2,'0'),b=document.createElement('b');
    b.textContent=money(c.p[i])+'  '+pct(c.p[i]);tip.replaceChildren(b,p(d.getDate())+'.'+p(d.getMonth()+1)+' '+p(d.getHours())+':'+p(d.getMinutes()));
    c.n.forEach((n,k)=>{{if(Math.abs(X(n)-X(i))<7){{const h=document.createElement('div');h.textContent=(k+1)+'. '+heads[k].textContent;tip.append(h)}}}});
    cross.setAttribute('x1',X(i));cross.setAttribute('x2',X(i));spot.setAttribute('cx',X(i));spot.setAttribute('cy',Y(c.p[i]));
    cross.setAttribute('visibility','visible');spot.setAttribute('visibility','visible');tip.hidden=false;
    const w=tip.offsetWidth;tip.style.left=(X(i)+w+14>W?Math.max(0,X(i)-w-12):X(i)+12)+'px';
  }},hide=()=>{{tip.hidden=true;cross.setAttribute('visibility','hidden');spot.setAttribute('visibility','hidden')}};
  box.onpointermove=box.onpointerdown=show;box.onpointerleave=hide;
}}
let redraw;addEventListener('resize',()=>{{clearTimeout(redraw);redraw=setTimeout(()=>{{if(!mov.hidden)drawCharts()}},120)}});
const lands=document.getElementById('lands'),landList=document.getElementById('landlist');
const starBtn=document.getElementById('stars'),starList=document.getElementById('starlist');
function openStars(on){{if(!starBtn)return;starList.hidden=!on;if(on){{const x=starBtn.getBoundingClientRect().left+200>innerWidth;starList.style.left=x?'auto':'0';starList.style.right=x?'0':'auto'}}starBtn.setAttribute('aria-expanded',on)}}
function setStars(n){{
  least=n;try{{localStorage.setItem('mn_stars',n)}}catch(e){{}}
  starList.querySelectorAll('button').forEach(b=>b.setAttribute('aria-pressed',+b.dataset.min===n));
  const name=starBtn.firstElementChild;starBtn.setAttribute('aria-pressed',n>0);
  if(n){{delete name.dataset.i;name.textContent='\u2605'.repeat(n)+(n<5?' +':'')}}else{{name.dataset.i='stars';name.textContent=UI[document.documentElement.lang].stars}}
}}
if(starBtn){{
  starBtn.onclick=()=>{{openLands(false);openStars(starList.hidden)}};
  starList.querySelectorAll('button').forEach(b=>b.onclick=()=>{{setStars(+b.dataset.min);openStars(false);favOn||tab==='mov'?showTab('all'):(f(),later())}});
}}
function openLands(on){{landList.hidden=!on;if(on){{const x=lands.getBoundingClientRect().left+200>innerWidth;landList.style.left=x?'auto':'0';landList.style.right=x?'0':'auto'}}lands.setAttribute('aria-expanded',on)}}
lands.onclick=()=>{{openStars(false);openLands(landList.hidden)}};
addEventListener('click',e=>{{if(!e.target.closest('.menu')){{openLands(false);openStars(false)}}}});
addEventListener('keydown',e=>{{if(e.key!=='Escape')return;if(!landList.hidden){{openLands(false);lands.focus()}}if(starBtn&&!starList.hidden){{openStars(false);starBtn.focus()}}}});
function showTab(k){{
  if(SEARCH&&k==='fav'&&favOn)k='';  // on a company's page the second press closes the favorites
  try{{k&&k!=='all'?sessionStorage.setItem('mn_tab',k):sessionStorage.removeItem('mn_tab')}}catch(e){{}}
  if(SEARCH&&k&&k!=='fav'){{location.href='/';return}}
  tab=k;favOn=k==='fav';
  tabs.forEach(b=>b.setAttribute('aria-pressed',b.dataset.tab===k));
  favList.hidden=!favOn;mov.hidden=k!=='mov';feed.hidden=favOn||k==='mov';openLands(false);
  const land=landList.querySelector('[data-tab="'+k+'"]'),name=lands.firstElementChild;  // the button shows the chosen country
  lands.setAttribute('aria-pressed',!!land);name.dataset.i=land?k:'lands';name.textContent=UI[document.documentElement.lang][name.dataset.i];
  favOn?drawFavs():k==='mov'?drawCharts():f();
  later();
}}
loadFavs();
rows.forEach(e=>{{
  const a=e.querySelector('a'),o=e.querySelector('.orig'),x={{u:a.href,e:o?o.textContent:a.textContent,t:{{}},s:e.querySelector('.s').textContent,d:+e.querySelector('.t').dataset.ts||0,n:+e.dataset.n||0}};
  for(const n of a.getAttributeNames())if(n.startsWith('data-t-'))x.t[n.slice(7)]=a.getAttribute(n);
  if(favs[x.u])favs[x.u].t={{...favs[x.u].t,...x.t}};  // a translation that arrived later
  e._x=x;e.prepend(dot(x));
}});
if(rows.some(e=>favs[e.querySelector('a').href]))saveFavs();
tabs.forEach(b=>b.onclick=()=>showTab(b.dataset.tab));
document.querySelectorAll('.brand,.back').forEach(a=>a.addEventListener('click',()=>{{try{{sessionStorage.removeItem('mn_tab')}}catch(e){{}}}}));
addEventListener('storage',e=>{{if(e.key==='mn_favs'){{loadFavs();favOn?drawFavs():paintDots()}}}});
// language switch: the page holds both the translated and the original headlines
const UI={ui_json},btns=[...document.querySelectorAll('.lang button[data-l]')];
rows.forEach(e=>{{const a=e.querySelector('a'),o=e.querySelector('.orig');e._h=[a,o,o?o.textContent:a.textContent]}});
// dark or light background; the button names the look it switches to
const themeBtn=document.getElementById('theme');
function paintTheme(){{
  const dark=document.documentElement.dataset.theme==='dark',name=themeBtn.querySelector('span');
  name.dataset.i=dark?'light':'dark';name.textContent=themeBtn.title=UI[document.documentElement.lang][name.dataset.i];
  themeBtn.querySelector('path').setAttribute('d',dark?'M12 8a4 4 0 1 0 0 8 4 4 0 0 0 0-8M12 2v2M12 20v2M2 12h2M20 12h2M4.9 4.9l1.4 1.4M17.7 17.7l1.4 1.4M4.9 19.1l1.4-1.4M17.7 6.3l1.4-1.4':'M20.5 14.5A8.5 8.5 0 0 1 9.5 3.5a8.5 8.5 0 1 0 11 11z');
  document.querySelector('meta[name=theme-color]').content=dark?'#0f1712':'#ffffff';
}}
function setTheme(dark){{if(dark)document.documentElement.dataset.theme='dark';else delete document.documentElement.dataset.theme;paintTheme()}}
themeBtn.onclick=()=>{{const dark=document.documentElement.dataset.theme!=='dark';setTheme(dark);try{{localStorage.setItem('mn_theme',dark?'dark':'light')}}catch(e){{}}}};
addEventListener('storage',e=>{{if(e.key==='mn_theme')setTheme(e.newValue==='dark')}});
function setLang(l){{
  const t=UI[l];
  document.documentElement.lang=l;document.title=t.title;q.placeholder=innerWidth<560?'Xunce, 3317, NVDA':t.ph;
  document.querySelectorAll('[data-i]').forEach(e=>{{e.textContent=t[e.dataset.i]}});
  rows.forEach(e=>{{const [a,o,en]=e._h,tr=a.getAttribute('data-t-'+l);a.textContent=tr||en;a.title=tr?en:'';if(o)o.hidden=!tr}});
  q.setAttribute('aria-label',t.ph);nameDays(l);paintTheme();favOn?drawFavs():paintDots();
  btns.forEach(b=>b.setAttribute('aria-pressed',b.dataset.l===l));later();
}}
// headlines the server could not translate are translated here, only those near the screen
const VIA={json.dumps(VIA)},PLAIN={json.dumps(PLAIN_WORDS)};
let known={{}};try{{known=JSON.parse(localStorage.getItem('mn_tr'))||{{}}}}catch(e){{}}
function put(e,l,text){{const a=e._h[0];a.setAttribute('data-t-'+l,text);e._x.t[l]=text;if(l===cur){{a.textContent=text;a.title=e._h[2]}}}}
async function ask(list,from,to){{
  const r=await fetch('https://translate.googleapis.com/translate_a/single?client=gtx&sl='+from+'&tl='+to+'&dt=t',{{method:'POST',credentials:'omit',body:new URLSearchParams({{q:list.join('\\n')}})}});
  if(!r.ok)throw r.status;
  const out=(await r.json())[0].map(x=>x[0]||'').join('').split('\\n').map(x=>x.trim());
  if(out.length===list.length)return out;
  if(list.length===1)return [out.join(' ')];
  const h=list.length>>1;return [...await ask(list.slice(0,h),from,to),...await ask(list.slice(h),from,to)];
}}
async function fill(){{
  if(busy||Date.now()<pause)return;
  busy=true;
  try{{
    while(cur!=='en'){{
      const l=cur,part=rows.filter(e=>{{
        if(!e.offsetParent||e._h[0].hasAttribute('data-t-'+l))return false;
        const b=e.getBoundingClientRect();return b.bottom>-innerHeight&&b.top<innerHeight*2.5;
      }}).slice(0,25);
      if(!part.length)break;
      let text=part.map(e=>Object.entries(PLAIN).reduce((s,[k,v])=>s.replace(new RegExp('\\\\b'+k+'\\\\b','gi'),v),e._h[2])),from='en';
      if(VIA[l]){{
        const ready=part.map(e=>e._h[0].getAttribute('data-t-'+VIA[l]));
        text=ready.every(Boolean)?ready:await ask(text,'en',VIA[l]);from=VIA[l];
        if(!ready.every(Boolean))part.forEach((e,i)=>{{put(e,from,text[i]);known[from+'|'+e._h[2]]=text[i]}});
      }}
      const out=await ask(text,from,l);
      part.forEach((e,i)=>{{put(e,l,out[i]||e._h[2]);known[l+'|'+e._h[2]]=out[i]||e._h[2]}});
      try{{known=Object.fromEntries(Object.entries(known).slice(-1500));localStorage.setItem('mn_tr',JSON.stringify(known))}}catch(e){{}}
    }}
  }}catch(e){{pause=Date.now()+60000}}  // refused or offline: the original headline stays
  busy=false;
}}
// notifications about big news, while the site is open in some tab
const bell=document.getElementById('bell'),sayBox=document.getElementById('say');
let bellAt=0,sayTimer;try{{bellAt=+localStorage.getItem('mn_bell')||0}}catch(e){{}}
if('serviceWorker' in navigator&&location.protocol!=='file:')navigator.serviceWorker.register('/sw.js').catch(()=>{{}});
function say(text,url){{
  const e=document.createElement(url?'a':'span');e.textContent=text;if(url){{e.href=url;e.target='_blank';e.rel='noopener'}}
  sayBox.replaceChildren(e);sayBox.hidden=false;clearTimeout(sayTimer);sayTimer=setTimeout(()=>sayBox.hidden=true,url?30000:8000);
}}
sayBox.onclick=()=>{{sayBox.hidden=true}};
async function ring(title,text,url,tag){{
  if(!('Notification' in window)||Notification.permission!=='granted')return say(title+'\\n'+text,url);
  const o={{body:text,tag,data:url,lang:cur}},reg=await navigator.serviceWorker?.getRegistration();
  if(reg&&reg.active)return reg.showNotification(title,o);
  try{{const n=new Notification(title,o);n.onclick=()=>{{open(url,'_blank','noopener');n.close()}}}}catch(e){{say(title+'\\n'+text,url)}}
}}
async function news(){{
  if(!bellAt||location.protocol==='file:')return;
  try{{
    const list=await (await fetch('/alerts')).json(),seen=new Set(JSON.parse(localStorage.getItem('mn_seen')||'[]'));
    // only what came out after the bell was pressed, and not news of many hours ago
    const add=list.filter(x=>!seen.has(x.id)&&x.d>Math.max(bellAt-18e5,Date.now()-6*36e5)).slice(0,3).reverse();
    list.forEach(x=>seen.add(x.id));localStorage.setItem('mn_seen',JSON.stringify([...seen].slice(-200)));
    for(const x of add){{
      let text=x.tr[cur]||x.e;
      if(cur!=='en'&&!x.tr[cur])try{{const v=VIA[cur],t=v&&!x.tr[v]?await ask([x.e],'en',v):[x.tr[v]||x.e];text=(await ask(t,v||'en',cur))[0]}}catch(e){{}}
      await ring('\u2605'.repeat(x.n)+(x.t.length?' '+x.t.join(', '):'')+' \u00b7 '+x.s,text,x.u,x.id);
    }}
  }}catch(e){{}}
}}
function paintBell(){{bell.setAttribute('aria-pressed',!!bellAt)}}
bell.onclick=async()=>{{
  if(bellAt){{bellAt=0;say(UI[cur].belloff)}}
  else{{
    let ok='Notification' in window&&Notification.permission==='granted';
    if(!ok&&'Notification' in window)ok=await Notification.requestPermission()==='granted';
    bellAt=Date.now();say(ok?UI[cur].bellon:UI[cur].bellno);
    if(ok)ring('manchmake',UI[cur].bellon,'/','on');
  }}
  try{{localStorage.setItem('mn_bell',bellAt)}}catch(e){{}}
  paintBell();
}};
paintBell();setTimeout(news,3000);setInterval(news,60000);
function later(){{clearTimeout(timer);timer=setTimeout(fill,150)}}
addEventListener('scroll',later,{{passive:true}});addEventListener('resize',later);
let cur=document.documentElement.lang;
rows.forEach(e=>{{for(const l of Object.keys(UI)){{const k=known[l+'|'+e._h[2]];if(k&&!e._h[0].hasAttribute('data-t-'+l))put(e,l,k)}}}});
try{{const s=localStorage.getItem('mn_lang');if(!SEARCH&&s&&UI[s])cur=s}}catch(e){{}}
if(starBtn)try{{setStars((v=>v<3?0:Math.min(5,v))(+localStorage.getItem('mn_stars')||0))}}catch(e){{}}
setLang(cur);
let start='all';
try{{start=sessionStorage.getItem('mn_tab')||'all'}}catch(e){{}}
showTab(SEARCH?(start==='fav'?'fav':''):tabs.some(b=>b.dataset.tab===start)?start:'all');
const first=cur;
btns.forEach(b=>b.onclick=()=>{{
  const l=b.dataset.l;
  try{{localStorage.setItem('mn_lang',l)}}catch(e){{}}
  // search results are translated only to the language in use, so another one is loaded
  if(SEARCH&&l!=='en'&&l!==first){{go(new URLSearchParams(location.search).get('q'),l);return}}
  cur=l;setLang(l);tab==='mov'?drawCharts():f();
}});
// company search: needs the running script, so it is off when the file is opened directly
const form=document.getElementById('s'),btn=document.getElementById('go');
function go(text,l){{
  btn.disabled=true;btn.textContent=UI[cur].wait;
  try{{sessionStorage.removeItem('q');sessionStorage.removeItem('mn_tab')}}catch(e){{}}
  location.href='/search?q='+encodeURIComponent(text)+'&l='+encodeURIComponent(l);
}}
if(location.protocol==='file:')btn.hidden=true;
form.onsubmit=e=>{{e.preventDefault();const v=q.value.trim();if(v&&!btn.hidden)go(v,cur)}};
addEventListener('pageshow',e=>{{if(e.persisted){{btn.disabled=false;btn.textContent=UI[cur].go;if(!SEARCH)q.value='';f()}}}});
</script></body></html>"""


# shows the notification when the page is in the background, and opens the news on a click
WORKER = """self.addEventListener('install',()=>self.skipWaiting());
self.addEventListener('activate',e=>e.waitUntil(clients.claim()));
self.addEventListener('notificationclick',e=>{e.notification.close();
if(/^https?:/.test(e.notification.data)||e.notification.data==='/')e.waitUntil(clients.openWindow(e.notification.data))});
"""


def alerts_json():
    return json.dumps([{"id": a["id"], "e": a["item"]["title"], "u": a["item"]["link"], "s": ", ".join(a["sites"][:3]),
                        "n": a["stars"], "t": sorted(symbols_of(a["item"]))[:4],
                        "tr": {c: v for c, v in a["item"].get("tr", {}).items() if v},
                        "d": int(a["item"]["date"].timestamp() * 1000)} for a in ALERTS[:12]], ensure_ascii=False)


LATEST = {"items": []}   # headlines of the last update, also used by the search
FOUND = {}               # recent searches: (text, language) -> (time, page)


def search_page(typed, lang):
    key = (typed.lower(), lang)
    cached = FOUND.get(key)
    if cached and time.time() - cached[0] < 240:
        return cached[1]
    info, items, errors = search_company(typed, LATEST["items"])
    for it in items:
        it.setdefault("stars", to_stars(base_points(it)))
    if lang != "en":
        translate_items(items, lang)
    page = render(items, errors, lang, search=info, typed=typed)
    if not errors:
        if len(FOUND) > 50:
            FOUND.clear()
        FOUND[key] = (time.time(), page)
    print(f"{datetime.now():%H:%M:%S}  search '{typed}': {len(items)} headlines")
    return page


WAIT_PAGE = """<!doctype html><html><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<meta http-equiv="refresh" content="%d"><title>Market News</title></head>
<body style="margin:0;min-height:100vh;font:16px/1.8 system-ui,sans-serif;text-align:center;padding:30vh 16px 0;box-sizing:border-box;color:#161616;background:#fff">
<script>try{if(localStorage.getItem('mn_theme')==='dark'){document.body.style.background='#0f1712';document.body.style.color='#e6eee7'}}catch(e){}</script>
<p>%s</p></body></html>"""
LOADING = WAIT_PAGE % (4, "Նորությունները բեռնվում են...<br>Новости загружаются...<br>Loading the news...")
BUSY = WAIT_PAGE % (30, "Շատ որոնումներ կան, մի քիչ սպասիր։<br>Слишком много запросов, подождите немного."
                        "<br>Too many searches, please wait a moment.")


class Limit:
    """Allows `count` calls per minute for each key."""

    def __init__(self, count):
        self.count, self.calls, self.lock = count, {}, threading.Lock()

    def ok(self, key):
        now = time.time()
        with self.lock:
            if len(self.calls) > 5000:
                self.calls.clear()
            recent = [t for t in self.calls.get(key, []) if now - t < 60]
            allowed = len(recent) < self.count
            self.calls[key] = recent + [now] if allowed else recent
        return allowed


PER_VISITOR, ALL_VISITORS = Limit(12), Limit(40)   # searches per minute on the public site
SLOTS = threading.BoundedSemaphore(4)              # searches running at the same time


class Handler(BaseHTTPRequestHandler):
    lang = "en"
    public = False   # True on the web site
    timeout = 30

    def reply(self, page, status=200, kind="text/html"):
        data = page.encode("utf-8")
        self.send_response(status)
        self.send_header("Content-Type", f"{kind}; charset=utf-8")
        self.send_header("Content-Length", str(len(data)))
        self.send_header("Cache-Control", "no-store")
        self.send_header("X-Content-Type-Options", "nosniff")
        self.send_header("Referrer-Policy", "no-referrer")
        self.send_header("Content-Security-Policy",
                         "default-src 'none'; style-src 'unsafe-inline' https://fonts.googleapis.com; "
                         "font-src https://fonts.gstatic.com; worker-src 'self'; connect-src 'self' https://translate.googleapis.com; script-src 'unsafe-inline'; "
                         "base-uri 'none'; form-action 'self'; frame-ancestors 'none'")
        self.end_headers()
        if self.command != "HEAD":
            try:
                self.wfile.write(data)
            except OSError:  # the browser left before the answer was ready
                pass

    def visitor(self):
        # the hosting puts the visitor's address first in this header
        return (self.headers.get("X-Forwarded-For") or self.client_address[0]).split(",")[0].strip()

    def do_GET(self):
        # at home, answer only to this computer's own address, not to other sites pointing here
        host = (self.headers.get("Host") or "").split(":")[0]
        if not self.public and host not in ("127.0.0.1", "localhost"):
            return self.send_error(403)
        url = urlsplit(self.path)
        try:
            if url.path == "/health":
                return self.reply("ok")
            if url.path == "/":
                return self.reply(LATEST.get("page") or LOADING)
            if url.path == "/alerts":
                return self.reply(alerts_json(), kind="application/json")
            if url.path == "/sw.js":
                return self.reply(WORKER, kind="text/javascript")
            if url.path != "/search":
                return self.send_error(404)
            args = parse_qs(url.query)
            typed = " ".join(args.get("q", [""])[0].split())[:80]
            lang = args.get("l", [self.lang])[0]
            if not typed:
                self.send_response(302)
                self.send_header("Location", "/")
                self.send_header("Content-Length", "0")
                return self.end_headers()
            if self.public and self.command == "HEAD":
                return self.reply("")
            if self.public and not (PER_VISITOR.ok(self.visitor()) and ALL_VISITORS.ok("all")):
                return self.reply(BUSY, 429)
            if not SLOTS.acquire(timeout=20):
                return self.reply(BUSY, 503)
            try:
                page = search_page(typed, lang if lang in page_langs(self.lang) else self.lang)
            finally:
                SLOTS.release()
            self.reply(page)
        except Exception as exc:
            print(f"   ! page error: {type(exc).__name__}: {exc}")
            self.send_error(500)

    do_HEAD = do_GET

    def log_message(self, *args):
        pass


class Server(ThreadingHTTPServer):
    daemon_threads = True
    allow_reuse_address = sys.platform != "win32"  # on Windows it would share a busy port


def start_server(lang):
    """Serves the page on this computer only; returns its address, or None."""
    Handler.lang = lang or "en"
    for port in (*range(PORT, PORT + 10), 0):
        try:
            server = Server(("127.0.0.1", port), Handler)
        except OSError:  # busy, for example a second copy of this script
            continue
        threading.Thread(target=server.serve_forever, daemon=True).start()
        return f"http://127.0.0.1:{server.server_address[1]}/"
    return None


def copy_translations(address):
    """After an upload the previous copy of the site still answers: take its translations over."""
    try:
        with urlopen(Request(address, headers={"User-Agent": "Mozilla/5.0"}), timeout=10) as resp:
            page = resp.read().decode("utf-8")
    except Exception:
        return 0
    if "const VIA=" not in page:  # made by a version with other translations
        return 0
    found = {}
    for attrs, title in re.findall(r'rel="noopener"((?: data-t-\w+="[^"]*")+)>[^<]*</a>'
                                   r'<div class="orig"[^>]*>([^<]*)</div>', page):
        for code, text in re.findall(r'data-t-(\w+)="([^"]*)"', attrs):
            mark = f"{code}<{VIA[code]}" if code in VIA else code
            found[f"{mark}|{html.unescape(title)}"] = html.unescape(text)
    if found:
        with CACHE_LOCK:
            CACHE_FILE.write_text(json.dumps({**found, **load_cache()}, ensure_ascii=False), encoding="utf-8")
    return len(found)


def run_site(lang):
    """Public web site: opens at once, then keeps the news up to date."""
    Handler.lang, Handler.public = lang or "en", True
    port = int(os.environ.get("PORT", 10000))
    server = Server(("0.0.0.0", port), Handler)
    threading.Thread(target=server.serve_forever, daemon=True).start()
    print(f"Site is running on port {port}", flush=True)
    if os.environ.get("RENDER_EXTERNAL_URL"):  # set by the hosting
        print(f"{copy_translations(os.environ['RENDER_EXTERNAL_URL'])} translations taken over", flush=True)
    while True:
        try:
            build(lang)
        except Exception as exc:
            print(f"   ! update failed: {type(exc).__name__}: {exc}", flush=True)
        for _ in range(2):     # between the full updates: only look for big news, for the notifications
            time.sleep(100)
            try:
                collect()
            except Exception as exc:
                print(f"   ! quick look failed: {type(exc).__name__}: {exc}", flush=True)
        time.sleep(100)


def build(lang=None):
    items, errors = collect()
    LATEST["items"] = items
    first = not LATEST.get("page")
    if first:  # show the headlines before the prices and translations are ready
        LATEST["page"] = render(items, errors, lang, loading=True)
    try:
        movers, problem = find_movers(items)
    except Exception as exc:  # the news must appear even if the screener fails
        movers, problem = None, f"{type(exc).__name__}: {exc}"
    if problem:
        errors.append(("Yahoo prices", problem))
    if movers is not None:    # otherwise keep the previous ones
        LATEST["movers"] = movers
    movers = LATEST.get("movers", [])
    for m in movers:
        for it in m["news"]:
            it.setdefault("stars", to_stars(base_points(it)))
    waiting = "movers" not in LATEST  # no prices yet since the start: do not say "nothing found"
    if first:
        LATEST["page"] = render(items, errors, lang, movers=movers, loading=waiting)
    for code in page_langs(lang):
        if code != "en":
            translate_items([it for m in movers for it in m["news"]] + items, code)
    LATEST["page"] = render(items, errors, lang, movers=movers, loading=waiting)
    OUTPUT.write_text(LATEST["page"], encoding="utf-8")
    print(f"{datetime.now():%H:%M:%S}  {len(items)} headlines, {len(movers)} rising stocks -> {OUTPUT}")
    for source, error in errors:
        print(f"   ! {source}: {error}")


def main():
    ap = argparse.ArgumentParser(description="US market news in one page")
    ap.add_argument("--watch", type=float, metavar="MIN", help="rebuild every MIN minutes")
    ap.add_argument("--open", action="store_true", help="open the page in the browser")
    ap.add_argument("--lang", default=DEFAULT_LANG, metavar="CODE",
                    help="language the page opens in: ru, hy, en (original) ...")
    ap.add_argument("--site", action="store_true", help="run as a public web site")
    args = ap.parse_args()
    if sys.stdout:  # never crash on folder names the console cannot display
        sys.stdout.reconfigure(errors="replace")
    if args.site:
        return run_site(args.lang)

    if len(sys.argv) == 1:  # started by double-click: open the page and keep updating
        args.open = True
        args.watch = 5
        print("Leave this window open: the news refresh every 5 minutes. Close it to stop.")

    build(args.lang)
    address = start_server(args.lang) if args.watch else None
    if address:
        print(f"Page with company search: {address}")
    if args.open:
        webbrowser.open(address or OUTPUT.as_uri())
    while args.watch:
        time.sleep(args.watch * 60)
        build(args.lang)


if __name__ == "__main__":
    main()
