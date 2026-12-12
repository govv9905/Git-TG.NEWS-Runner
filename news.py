"""Git-TG.NEWS | GitHub Actions 工作流见 .github/workflows/news.yml。"""

import argparse
import calendar
import hashlib
import html
import json
import logging
import os
import re
import tempfile
import time
import unicodedata
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from contextlib import contextmanager, nullcontext
from dataclasses import dataclass, field
from datetime import datetime, timedelta, timezone
from decimal import Decimal, InvalidOperation
from email.utils import parsedate_to_datetime
from html.parser import HTMLParser
from pathlib import Path
from urllib.parse import parse_qsl, urlencode, urljoin, urlsplit, urlunsplit

import feedparser
import requests
from dotenv import load_dotenv

ROOT = Path(__file__).resolve().parent
LOG = logging.getLogger("git-tg-news")
BEIJING = timezone(timedelta(hours=8))
KEEP_SECONDS = 7 * 24 * 3600
MAX_RECORDS = 5000
MAX_STATE_BYTES = 2 * 1024 * 1024
TELEGRAM_DELETE_WINDOW = 48 * 3600
TELEGRAM_DELETE_BATCH = 100
TELEGRAM_DELETE_PER_RUN = 300
MAX_RECORD_KEYS = 16
MATCH_TITLE_WINDOW = 6 * 3600
MATCH_BODY_WINDOW = 8 * 3600
MARKET_EVENT_WINDOWS = {"price": 3600, "transfer": 30 * 60, "whale_alert_transfer": 30 * 60}
MIN_BODY_CHARS = 32
MAX_BODY_CHARS = 650
BODY_LABEL = re.compile(r"^(?:【(?:快讯|消息|速报|要闻)】|\[(?:快讯|消息|速报|要闻)\])\s*")
SOURCE_SUFFIX = re.compile(r"(?:电报|新闻|快讯|资讯)$")
SOURCE_LEAD = re.compile(r"^(?:\s*[:：,，]\s*|\s*(?:\d{1,2}月\d{1,2}日\s*)?(?:报道|消息|电|讯)\s*[:,：，]\s*)")
BODY_FOOTER = re.compile(
    r"(?:[。.!！]\s*|\s+)(?:本文仅供参考[,，]不构成投资建议|点击阅读原文|阅读原文|"
    r"原文链接\s*[:：]\s*https?://\S+)[。.!！]?$"
)
BODY_SEPARATORS = re.compile(r"""[\s，,。；;:：、“”"‘’]+""")
FACT_NUMBER = re.compile(
    r"[+\-−]?(?:\d{1,3}(?:,\d{3})+|\d+)(?:\.\d+)?(?:/\d+(?:\.\d+)?)?"
    r"(?:\s*(?:%|万亿|亿美元|万元|美元|美分|人民币|港元|欧元|日元|亿元|亿|万|"
    r"个百分点|基点|bps?|倍|月|日|年|小时))?"
)
FACT_DIRECTION = (
    ("rise", re.compile(r"上涨|上扬|攀升|走高|升至|拉升|回升|涨幅")),
    ("fall", re.compile(r"下跌|走低|回落|跌至|跳水|下挫|跌幅")),
    ("raise", re.compile(r"上调|加息|调高")),
    ("cut", re.compile(r"下调|降息|调低")),
    ("inflow", re.compile(r"流入|增持")),
    ("outflow", re.compile(r"流出|减持")),
    ("break_above", re.compile(r"升破|突破")),
    ("break_below", re.compile(r"跌破|失守")),
)
FACT_WARNING = re.compile(r"否认|辟谣|澄清|更正|修正|撤回|取消|暂停|停止|反转|尚未|仍未|未能|未获|未确认|不实|暂无|不会|不再|否决|推迟|延后")
PRICE_MARKET_ASSETS = {"比特币": "btc", "bitcoin": "btc", "btc": "btc",
                       "以太坊": "eth", "ethereum": "eth", "eth": "eth"}
PRICE_BREAK_BELOW = {"跌破", "下破", "跌穿", "失守", "break below", "breaks below", "crosses below"}
PRICE_CROSSING = re.compile(
    r"(?P<asset>比特币|bitcoin|btc|以太坊|ethereum|eth)\s*"
    r"(?:(?:价格|报价|现价|刚刚|短线|短时|盘中|已)\s*){0,3}"
    r"(?P<crossing>突破|上破|升破|涨破|站上|跌破|下破|跌穿|失守|breaks?\s+(?:above|below)|crosses\s+(?:above|below))"
    r"\s*(?P<dollar>us\$|\$)?\s*(?P<level>(?:\d{1,3}(?:,\d{3})+|\d+)(?:\.\d+)?)"
    r"\s*(?P<scale>万|[km])?\s*(?P<currency>美元|美金|usdt|usdc|usd)?\s*(?:整数关口|关口|大关)?"
    r"(?:\s*[,。;:]\s*(?P<change>.+))?"
)
PRICE_CHANGE = re.compile(
    r"(?P<period>日内|盘中|今日|(?:过去)?\s*24\s*(?:小时|h))?\s*"
    r"(?:累计)?(?P<direction>涨幅|跌幅|上涨|下跌|涨|跌|up|down)"
    r"\s*(?:为|约|达)?\s*(?P<value>[+\-−]?\d{1,3}(?:\.\d{1,6})?)\s*%"
    r"(?:\s+(?P<english>intraday|today|on the day|(?:in (?:the )?(?:last |past )?)?24\s*(?:hours?|h)))?"
)
TRANSFER_REPORTER = re.compile(r"^(?:链上监测|链上快讯|(?:据\s*)?whale alert(?:\s*监测)?)\s*[:,：，]\s*")
TRANSFER_MINER = re.compile(
    r"^(?:某|一位|该)?\s*(?P<year>(?:19|20)\d{2})\s*年\s*(?:的\s*)?"
    r"(?:(?:早期|远古|古早)\s*)?(?:(?:比特币|btc)\s*)?矿工\s*"
)
TRANSFER_COMPLETED = re.compile(r"^(?:或\s*)?(?:已\s*)?完成\s*")
TRANSFER_AMOUNT = r"(?:\d{1,3}(?:,\d{3})+|\d+)(?:\.\d+)?"
TRANSFER_ASSET = r"比特币|bitcoin|btc|以太坊|ethereum|eth"
TRANSFER_MOVE = r"(?:发生\s*)?(?:一笔\s*)?(?:大额\s*)?(?:迁移|转移|转账|划转|transferred)"
TRANSFER_QUANTITY_FIRST = re.compile(
    rf"(?P<quantity>{TRANSFER_AMOUNT})\s*(?:枚|个)?\s*(?P<asset>{TRANSFER_ASSET})\s*{TRANSFER_MOVE}"
)
TRANSFER_ASSET_FIRST = re.compile(
    rf"(?P<asset>{TRANSFER_ASSET})\s*{TRANSFER_MOVE}\s*(?P<quantity>{TRANSFER_AMOUNT})\s*(?:枚|个)?"
)
TRANSFER_ACTION_FIRST = re.compile(
    rf"{TRANSFER_MOVE}\s*(?P<quantity>{TRANSFER_AMOUNT})\s*(?:枚|个)?\s*(?P<asset>{TRANSFER_ASSET})"
)
TRANSFER_VALUE = re.compile(
    rf"\s*[,;:。]\s*(?:价值|估值|约合|折合|worth)\s*(?:约|大约|approximately|about)?\s*"
    rf"(?P<dollar>us\$|\$)?\s*(?P<amount>{TRANSFER_AMOUNT})\s*"
    r"(?P<scale>万|亿|million|billion|[mb])?\s*(?P<currency>美元|美金|usd)?"
)
WHALE_TRANSACTION_PATH = re.compile(r"/transaction/([a-z0-9-]{2,32})/([A-Za-z0-9]{16,128})/?")
WHALE_TRANSFER_TITLE = re.compile(
    rf"^[^\w]*?(?P<quantity>{TRANSFER_AMOUNT})\s*\$(?P<asset>[a-z0-9]{{2,15}})"
    rf"\s*\(\s*\$?{TRANSFER_AMOUNT}\s+usd\s*\)\s+transferred\s+from\s+"
    r"(?P<sender>.+?)\s+to\s+(?P<recipient>.+?)\s*[.!。]*$"
)
UNKNOWN_WALLET = re.compile(r"(?:unknown(?: new)?|new) wallet")
DEFAULT_MAX_MESSAGES_PER_RUN = 5
MAX_FEED_BYTES = 5 * 1024 * 1024
TIMEOUT = (5, 12)
ATTEMPTS = 3
DIGEST = re.compile(r"[0-9a-f]{64}")
TRACKING = {"fbclid", "gclid", "msclkid", "igshid"}
TELEGRAM_FEED = re.compile(r"https://t\.me/s/([A-Za-z0-9_]{5,32})/?")
HYPERLIQUID_INFO = "https://api.hyperliquid.xyz/info"
BYBIT_SUMMARY = "https://marketlight.ai/bt/api/public/liquidations/summary?hours=1"
MARKET_FEEDS = {"hyperliquid": HYPERLIQUID_INFO, "bybit_summary": BYBIT_SUMMARY}
WALLET_ADDRESS = re.compile(r"0x[0-9a-fA-F]{40}")
MARKET_SYMBOLS = {"BTC", "ETH", "SOL", "HYPE"}
POSITION_ACTIONS = {
    "Open Long": "建仓多仓", "Open Short": "建仓空仓",
    "Close Long": "平仓多仓", "Close Short": "平仓空仓",
    "Long > Short": "平仓后转空", "Short > Long": "平仓后转多",
}


@dataclass(frozen=True)
class Feed:
    name: str
    url: str
    fallback_urls: tuple[str, ...] = ()
    source_page: str | None = None
    kind: str = "feed"
    wallets: tuple[str, ...] = ()
    min_usd: int = 0
    extra_keywords: tuple[tuple[str, re.Pattern], ...] = ()


@dataclass(frozen=True)
class Article:
    source: str
    title: str
    summary: str
    link: str
    published: int
    has_article_link: bool = True
    event_key: str | None = None
    whale_transaction: tuple[str, str] | None = None


@dataclass(frozen=True)
class ShortNewsBody:
    text: str
    receipt: dict


@dataclass
class NewsGroup:
    first: Article
    keys: set[str]
    headlines: dict[str, list[int]]
    sources: set[str] = field(default_factory=set)
    keywords: set[str] = field(default_factory=set)
    body: ShortNewsBody | None = None
    body_repeats: int = 0
    market_event: dict | None = None
    market_repeats: Counter = field(default_factory=Counter)
    whale_posts: set[str] = field(default_factory=set)

    @property
    def repeat_count(self):
        return len(self.sources) - 1 + max(0, len(self.whale_posts) - 1)

    def absorb(self, other):
        self.keys.update(other.keys)
        for headline, times in other.headlines.items():
            self.headlines.setdefault(headline, []).extend(times)
        self.sources.update(other.sources)
        self.keywords.update(other.keywords)
        self.body_repeats += other.body_repeats
        self.market_repeats.update(other.market_repeats)
        self.whale_posts.update(other.whale_posts)


class DeliveryError(RuntimeError):
    def __init__(self, message, *, uncertain=False, stop=False):
        super().__init__(message)
        self.uncertain = uncertain
        self.stop = stop


def plain(value):
    return " ".join(html.unescape(re.sub(r"<[^<>]{0,512}>", " ", str(value))).split())


def normalize(value):
    return unicodedata.normalize("NFKC", plain(value)).casefold()


def make_matcher(words):
    patterns = {}
    for display in map(plain, words):
        word = normalize(display)
        if not word or word in patterns:
            continue
        pattern = re.escape(word)
        # ASCII 边界允许“美国CPI公布”，防止 FED 误匹配 feed。
        if word[0].isascii() and word[0].isalnum():
            pattern = r"(?<![a-z0-9_])" + pattern
        if word[-1].isascii() and word[-1].isalnum():
            pattern += r"(?![a-z0-9_])"
        patterns[word] = (display, re.compile(pattern))
    if not patterns:
        raise ValueError("keywords 至少需要一个非空关键词")
    return tuple(patterns.values())


def web_url(url):
    if not isinstance(url, str) or len(url) > 2048 or re.search(r"[\s\x00-\x1f\x7f\\]", url):
        return False
    try:
        parts = urlsplit(url)
        _ = parts.port
        return parts.scheme in ("http", "https") and bool(parts.hostname) and parts.username is None
    except ValueError:
        return False


def read_config(path):
    with path.open(encoding="utf-8-sig") as f:
        config = json.load(f)
    if not isinstance(config, dict):
        raise ValueError("配置顶层必须是 JSON 对象")
    sources = config.get("sources")
    if not isinstance(sources, list) or not sources:
        raise ValueError("sources 至少需要一个订阅源")
    feeds, seen = [], set()
    for source in sources:
        if not isinstance(source, dict):
            raise ValueError("sources 的每一项需要 name 和 url")
        name, url = source.get("name"), source.get("url")
        if not isinstance(name, str) or not plain(name) or not web_url(url):
            raise ValueError("RSS 源需要有效的名称和 HTTP(S) 地址")
        alternates = source.get("fallback_urls", [])
        if not isinstance(alternates, list) or not all(web_url(u) for u in alternates):
            raise ValueError("fallback_urls 必须是有效的 HTTP(S) 地址列表")
        fallbacks = tuple(u for u in dict.fromkeys(alternates) if u != url)
        source_page = source.get("source_page")
        if source_page is not None and not web_url(source_page):
            raise ValueError("source_page 必须是有效的 HTTP(S) 来源栏目地址")
        kind = source.get("type", "feed")
        if not isinstance(kind, str) or (kind != "feed" and kind not in MARKET_FEEDS):
            raise ValueError("未知的订阅类型")
        words_for_source = source.get("extra_keywords", [])
        if not isinstance(words_for_source, list) or not all(isinstance(w, str) and plain(w) for w in words_for_source):
            raise ValueError("extra_keywords 必须是非空字符串的列表")
        extra_matcher = make_matcher(words_for_source) if words_for_source else ()
        min_usd = source.get("min_usd", 0)
        wallets = source.get("wallets", [])
        if not isinstance(wallets, list):
            raise ValueError("wallets 必须是地址列表")
        if kind in MARKET_FEEDS:
            if url != MARKET_FEEDS[kind] or fallbacks or type(min_usd) is not int or not 1 <= min_usd <= 10**10:
                raise ValueError("结构化数据源需使用指定接口，并设置有效的美元阈值")
        if kind == "hyperliquid":
            if (not 1 <= len(wallets) <= 8
                    or not all(isinstance(w, str) and WALLET_ADDRESS.fullmatch(w) for w in wallets)):
                raise ValueError("Hyperliquid 需要 1–8 个公开钱包地址")
        elif wallets:
            raise ValueError("wallets 仅用于 Hyperliquid")
        if url not in seen:
            seen.add(url)
            feeds.append(Feed(plain(name)[:100], url, fallbacks, source_page, kind,
                              tuple(dict.fromkeys(wallet.lower() for wallet in wallets)), min_usd, extra_matcher))
    words = config.get("keywords")
    if not isinstance(words, list) or not all(isinstance(w, str) for w in words):
        raise ValueError("keywords 必须是字符串列表")
    backfill = config.get("initial_backfill_minutes", 0)
    age = config.get("max_age_hours", 24)
    if type(age) is not int or not 1 <= age <= 168:
        raise ValueError("max_age_hours 必须是 1–168 的整数")
    if type(backfill) is not int or not 0 <= backfill <= age * 60:
        raise ValueError("initial_backfill_minutes 必须在 0 到 max_age_hours × 60 之间")
    limit = config.get("max_messages_per_run", DEFAULT_MAX_MESSAGES_PER_RUN)
    if type(limit) is not int or not 1 <= limit <= 20:
        raise ValueError("max_messages_per_run 必须是 1–20 的整数")
    retention = config.get("telegram_retention_hours", 0)
    if type(retention) is not int or not 0 <= retention <= 47:
        raise ValueError("telegram_retention_hours 必须是 0–47 的整数，0 表示关闭")
    return feeds, make_matcher(words), backfill, age, limit, retention


def retry_after(raw):
    try:
        return max(0.0, float(int(raw)))
    except (ValueError, TypeError, OverflowError):
        try:
            return max(0.0, parsedate_to_datetime(raw).timestamp() - time.time())
        except (ValueError, TypeError, IndexError, OverflowError):
            return None


def fetch_feed(feed):
    if feed.kind == "hyperliquid":
        return fetch_hyperliquid(feed)
    if feed.kind == "bybit_summary":
        return fetch_bybit_summary(feed)
    empty = False
    for index, url in enumerate((feed.url, *feed.fallback_urls)):
        if index:
            LOG.info("%s｜尝试备用 RSS", feed.name)
        articles = fetch_feed_url(feed, url)
        if articles:
            return articles
        if articles is not None:
            empty = True
    return [] if empty else None


class TelegramChannelFeed(HTMLParser):
    def __init__(self, source, channel):
        super().__init__()
        self.source = source
        self.whale_alert = channel.casefold() == "whale_alert_io"
        self.transactions = set()
        self.post_url = re.compile(rf"{re.escape(channel)}/[1-9][0-9]*", re.IGNORECASE)
        self.articles = []
        self.post = ""
        self.timestamp = ""
        self.fragments = []
        self.depth = 0

    def finish_post(self):
        lines = [plain(line) for line in "".join(self.fragments).splitlines()]
        lines = [line for line in lines if line and not line.startswith(("https://", "http://"))]
        if not (self.post and self.timestamp and lines):
            return
        try:
            published = datetime.fromisoformat(self.timestamp)
            if published.tzinfo is None:
                return
        except ValueError:
            return
        summary = " ".join(lines)
        # If the first line is only a label or emoji, include the next line in the title.
        title = lines[0] if len(lines[0]) >= 30 else " ".join(lines[:2])
        transaction = next(iter(self.transactions)) if len(self.transactions) == 1 else None
        self.articles.append(Article(
            self.source, title[:500], summary, f"https://t.me/{self.post}", int(published.timestamp()),
            whale_transaction=transaction,
        ))

    def handle_starttag(self, tag, attrs):
        attrs = dict(attrs)
        classes = (attrs.get("class") or "").split()
        if tag == "div" and self.post_url.fullmatch(attrs.get("data-post") or ""):
            self.finish_post()
            self.post = attrs["data-post"]
            self.timestamp = ""
            self.fragments = []
            self.transactions.clear()
            self.depth = 0
        if not self.post:
            return
        if tag == "div":
            if self.depth:
                self.depth += 1
            elif "tgme_widget_message_text" in classes:
                self.depth = 1
        elif tag == "br" and self.depth:
            self.fragments.append("\n")
        elif tag == "a" and self.depth and self.whale_alert:
            href = attrs.get("href") or ""
            if web_url(href):
                parts = urlsplit(href)
                if parts.scheme == "https" and parts.hostname in {"whale-alert.io", "www.whale-alert.io"}:
                    identity = WHALE_TRANSACTION_PATH.fullmatch(parts.path)
                    if identity:
                        network, txid = identity.groups()
                        if re.fullmatch(r"(?:0x)?[0-9a-fA-F]{64}", txid):
                            txid = txid.lower()
                        self.transactions.add((network, txid))
        elif tag == "time" and not self.depth and "time" in classes:
            self.timestamp = attrs.get("datetime") or ""

    def handle_endtag(self, tag):
        if tag == "div" and self.depth:
            self.depth -= 1

    def handle_data(self, data):
        if self.depth:
            self.fragments.append(data)


def fetch_feed_url(feed, url):
    telegram_feed = TELEGRAM_FEED.fullmatch(url)
    for attempt in range(ATTEMPTS):
        delay = 2 ** attempt
        try:
            with requests.get(url, timeout=TIMEOUT, stream=True, allow_redirects=not telegram_feed, headers={
                "User-Agent": "Git-TG.NEWS/1.0",
                "Accept": ("text/html" if telegram_feed else
                           "application/rss+xml, application/atom+xml, application/xml, text/xml, */*;q=0.2"),
            }) as response:
                status = response.status_code
                if status in (408, 425, 429, 500, 502, 503, 504):
                    LOG.warning("%s｜HTTP %d（尝试 %d/%d）", feed.name, status, attempt + 1, ATTEMPTS)
                    provided = retry_after(response.headers.get("Retry-After"))
                    if provided is not None:
                        if provided > 30:
                            return None
                        delay = max(delay, provided)
                elif status != 200:
                    LOG.warning("%s｜HTTP %d", feed.name, status)
                    return None
                else:
                    data = bytearray()
                    for chunk in response.iter_content(chunk_size=32768):
                        data.extend(chunk)
                        if len(data) > MAX_FEED_BYTES:
                            LOG.warning("%s｜RSS 响应超过 5 MiB", feed.name)
                            return None
                    if telegram_feed:
                        parser = TelegramChannelFeed(feed.name, telegram_feed.group(1))
                        parser.feed(data.decode("utf-8", errors="replace"))
                        parser.close()
                        parser.finish_post()
                        if not parser.articles:
                            LOG.warning("%s｜未从频道预览读取到带时间的文本消息", feed.name)
                            return None
                        LOG.info("%s｜读取 %d 条可用消息", feed.name, len(parser.articles))
                        return parser.articles
                    parsed = feedparser.parse(bytes(data), sanitize_html=True)
                    if not parsed.version or (parsed.bozo and not parsed.entries):
                        LOG.warning("%s｜响应不是可用的 RSS/Atom", feed.name)
                        return None
                    articles, missing_date, missing_link = [], 0, 0
                    for entry in parsed.entries:
                        raw_link = entry.get("link") or ""
                        link = urljoin(response.url, raw_link) if raw_link else ""
                        title = plain(entry.get("title") or "")
                        if not title:
                            continue
                        has_article_link = web_url(link)
                        if not has_article_link:
                            missing_link += 1
                            if not feed.source_page:
                                continue
                            link = feed.source_page
                        stamp = entry.get("published_parsed") or entry.get("updated_parsed")
                        try:
                            published = calendar.timegm(stamp) if stamp is not None else None
                        except (ValueError, TypeError, OverflowError, IndexError):
                            published = None
                        if published is None:
                            missing_date += 1
                            continue
                        articles.append(Article(feed.name, title, plain(entry.get("summary") or ""),
                                                link, published, has_article_link))
                    if missing_link:
                        action = "使用来源栏目" if feed.source_page else "已跳过"
                        LOG.info("%s｜%d 条缺少单篇链接，%s", feed.name, missing_link, action)
                    if missing_date:
                        LOG.warning("%s｜跳过 %d 条未提供可解析发布时间的消息", feed.name, missing_date)
                    LOG.info("%s｜读取 %d 条可用消息", feed.name, len(articles))
                    return articles
        except (requests.RequestException, ValueError) as error:
            # 异常正文可能含请求地址，只记录异常类型。
            LOG.warning("%s｜%s（尝试 %d/%d）", feed.name, type(error).__name__, attempt + 1, ATTEMPTS)
        if attempt + 1 < ATTEMPTS:
            time.sleep(delay)
    return None


def public_market_json(method, url, *, payload=None):
    for attempt in range(2):
        try:
            with requests.request(method, url, json=payload, timeout=(4, 8),
                                  allow_redirects=False, stream=True,
                                  headers={"Accept": "application/json", "User-Agent": "Git-TG.NEWS/1.0"}) as response:
                if response.status_code == 200:
                    data = bytearray()
                    for chunk in response.iter_content(chunk_size=32768):
                        data.extend(chunk)
                        if len(data) > MAX_FEED_BYTES:
                            return None
                    return json.loads(data)
                if response.status_code not in (408, 429, 500, 502, 503, 504):
                    return None
                limit = retry_after(response.headers.get("Retry-After"))
                if limit is not None and limit > 2:
                    return None
        except (requests.RequestException, ValueError):
            pass
        if attempt == 0:
            time.sleep(2)
    return None


def market_amount(value):
    if type(value) not in (str, int, float) or len(str(value)) > 40:
        return None
    try:
        amount = Decimal(str(value))
    except InvalidOperation:
        return None
    return amount if amount.is_finite() and 0 <= amount <= 10**13 else None


def hyperliquid_fills(wallet, start, end):
    intervals = [(start, end)]
    fills = []
    for _ in range(7):
        first, last = intervals.pop()
        payload = {"type": "userFillsByTime", "user": wallet, "startTime": first, "endTime": last}
        page = public_market_json("POST", HYPERLIQUID_INFO, payload=payload)
        if not isinstance(page, list):
            return None
        if len(page) < 2000:
            fills.extend(page)
            if not intervals:
                return fills
        elif last - first > 60_000:
            # Split a capped page by time; keep a fixed request budget per wallet per run.
            middle = (first + last) // 2
            intervals.extend(((first, middle), (middle + 1, last)))
        else:
            return None
    return None


def hyperliquid_articles(feed, wallet, fills):
    orders = {}
    seen = set()
    for fill in fills:
        if not isinstance(fill, dict):
            continue
        trade_id, order_id, stamp = (fill.get(key) for key in ("tid", "oid", "time"))
        coin, direction = fill.get("coin"), fill.get("dir")
        if (not isinstance(coin, str) or coin not in MARKET_SYMBOLS or not isinstance(direction, str)
                or direction not in POSITION_ACTIONS or any(type(v) is not int or v <= 0 for v in (trade_id, order_id, stamp))
                or trade_id in seen):
            continue
        price, size = market_amount(fill.get("px")), market_amount(fill.get("sz"))
        if not price or not size:
            continue
        seen.add(trade_id)
        liq = fill.get("liquidation")
        is_liquidated = isinstance(liq, dict) and str(liq.get("liquidatedUser", "")).lower() == wallet
        action = POSITION_ACTIONS[direction]
        if is_liquidated:
            action = {"Close Long": "清算多仓", "Close Short": "清算空仓"}.get(direction, "清算")
        key = order_id, coin, action
        total, latest = orders.get(key, (Decimal(0), 0))
        orders[key] = total + price * size, max(latest, stamp)
    for (order_id, coin, action), (total, latest) in orders.items():
        if total >= feed.min_usd:
            address = f"{wallet[:8]}…{wallet[-4:]}"
            title = f"巨鲸 {address} {action} {coin}｜成交名义金额约 {total:,.0f} 美元"
            url = f"https://app.hyperliquid.xyz/explorer/address/{wallet}"
            yield Article(feed.name, title, "", url, latest // 1000,
                          has_article_link=False, event_key=f"hyperliquid:{wallet}:{order_id}:{coin}:{action}")


def fetch_hyperliquid(feed):
    end = int(time.time() * 1000)
    articles = []
    available = 0
    for wallet in feed.wallets:
        fills = hyperliquid_fills(wallet, end - 2 * 3600 * 1000, end)
        if fills is not None:
            available += 1
            articles.extend(hyperliquid_articles(feed, wallet, fills))
    if available < len(feed.wallets):
        LOG.warning("Hyperliquid 钱包可用 %d/%d", available, len(feed.wallets),
                    extra={"public_summary": True})
    return articles if available else None


def fetch_bybit_summary(feed):
    data = public_market_json("GET", BYBIT_SUMMARY)
    if not isinstance(data, dict) or not isinstance(data.get("byExchange"), dict):
        return None
    start, end = data.get("fromMs"), data.get("toMs")
    amounts = data["byExchange"].get("bybit-perp")
    now = int(time.time())
    if (type(start) is not int or type(end) is not int or end - start != 3_600_000
            or not now - 15 * 60 <= end // 1000 <= now + 60 or not isinstance(amounts, dict)):
        return None
    longs, shorts = market_amount(amounts.get("long")), market_amount(amounts.get("short"))
    if longs is None or shorts is None:
        return None
    total = longs + shorts
    if total < feed.min_usd:
        return []
    stamp = end // 1000
    title = f"Bybit 近 1 小时清算约 {total:,.0f} 美元｜多仓 {longs:,.0f}｜空仓 {shorts:,.0f}"
    return [Article(feed.name, title, "", feed.source_page or "https://marketlight.ai/developers", stamp,
                    has_article_link=False, event_key=f"bybit-hour:{stamp // 3600}")]


def digest(value):
    return hashlib.sha256(value.encode("utf-8")).hexdigest()


def article_keys(article):
    if article.event_key:
        return [digest("market:" + article.event_key)]
    title_key = digest(f"title:{normalize(article.title)}:{article.published // 60}")
    if not article.has_article_link:
        return [title_key]
    parts = urlsplit(article.link)
    pairs = parse_qsl(parts.query, keep_blank_values=True)
    params = sorted((k, v) for k, v in pairs if not k.lower().startswith("utm_") and k.lower() not in TRACKING)
    fragment = parts.fragment if parts.fragment.startswith(("/", "!/")) else ""
    url = urlunsplit((parts.scheme, parts.netloc.lower(), parts.path or "/", urlencode(params), fragment))
    url_key = digest("url:" + url)
    if article.whale_transaction:
        network, txid = article.whale_transaction
        return [url_key, digest(f"whale-alert-tx:{network}:{txid}")]
    return [url_key, title_key]


def headline_key(article):
    if article.event_key or article.whale_transaction:
        return None
    title = normalize(article.title).rstrip("。.!！?？ ")
    return digest("headline:" + title) if len(title) >= 8 else None


def recent_headline(headlines, headline, published):
    return any(abs(published - timestamp) <= MATCH_TITLE_WINDOW for timestamp in headlines.get(headline, ()))


def fact_fingerprints(value):
    numbers = [re.sub(r"[\s,]", "", x.group()).replace("−", "-") for x in FACT_NUMBER.finditer(value)]
    directions = [name for name, pattern in FACT_DIRECTION if pattern.search(value)]
    warnings = sorted(set(FACT_WARNING.findall(value)))
    return [digest("|".join(items)) if items else "" for items in (numbers, directions, warnings)]


def strip_source_prefix(value, source):
    text = BODY_LABEL.sub("", normalize(value), count=1)
    source = normalize(source).split("-", 1)[0].strip()
    for label in (source, SOURCE_SUFFIX.sub("", source)):
        if label and text.startswith(label):
            lead = SOURCE_LEAD.match(text[len(label):])
            if lead:
                return text[len(label) + lead.end():]
    return text


def short_news_body(article):
    summary = strip_source_prefix(article.summary, article.source)
    summary = BODY_FOOTER.sub("", summary).strip(" .。!！")
    text = BODY_SEPARATORS.sub("", summary)
    if (sum(char.isalnum() for char in text) < MIN_BODY_CHARS or len(text) > MAX_BODY_CHARS
            or text == BODY_SEPARATORS.sub("", normalize(article.title)).strip(".!?！？")):
        return None
    facts = fact_fingerprints(summary)
    receipt = {
        "fingerprint": digest("body:" + text),
        "source": digest("source:" + normalize(article.source)),
        "published": article.published,
        "facts": facts,
        "title_facts": fact_fingerprints(normalize(article.title)),
    }
    return ShortNewsBody(text, receipt)


def compatible_body(left, right):
    if (left["source"] == right["source"] or abs(left["published"] - right["published"]) > MATCH_BODY_WINDOW
            or left["facts"] != right["facts"]):
        return False
    left_title, right_title = left["title_facts"], right["title_facts"]
    # Warnings must agree even when only one headline has one. Compare reported values or directions when both disclose them.
    return (left_title[2] == right_title[2]
            and all(not a or not b or a == b for a, b in zip(left_title[:2], right_title[:2])))


def same_short_news(left, right):
    if not compatible_body(left.receipt, right.receipt):
        return False
    short, long = sorted((left.text, right.text), key=len)
    return len(short) * 10 >= len(long) * 9 and (long.startswith(short) or long.endswith(short))


def valid_body_receipt(value):
    if not isinstance(value, dict) or value.keys() != {"fingerprint", "source", "published", "facts", "title_facts"}:
        return False
    return (type(value["published"]) is int
            and all(isinstance(value[key], str) and DIGEST.fullmatch(value[key]) for key in ("fingerprint", "source"))
            and all(isinstance(items, list) and len(items) == 3
                    and all(isinstance(item, str) and (not item or DIGEST.fullmatch(item)) for item in items)
                    for items in (value["facts"], value["title_facts"])))


def price_move_fingerprint(article):
    # Require the entire headline to be one price crossing, optionally followed by its percentage move.
    title = strip_source_prefix(article.title, article.source).strip(" .。!?！？")
    if len(title) > 200:
        return None
    move = PRICE_CROSSING.fullmatch(title)
    if not move:
        return None
    amount = move["level"].replace(",", "")
    currency = move["currency"] or "usd"
    if len(amount) > 16 or (move["dollar"] and currency in {"usdt", "usdc"}):
        return None
    currency = "usd" if currency in {"美元", "美金"} else currency
    scale = {"万": 10_000, "k": 1_000, "m": 1_000_000}.get(move["scale"], 1)
    price = (Decimal(amount) * scale).normalize()
    if price <= 0:
        return None
    crossing = "below" if " ".join(move["crossing"].split()) in PRICE_BREAK_BELOW else "above"
    period, rate = "", ""
    if move["change"]:
        change = PRICE_CHANGE.fullmatch(move["change"].strip())
        if not change or (change["period"] and change["english"]):
            return None
        word = change["direction"]
        signed = change["value"].replace("−", "-")
        down = "跌" in word or word == "down"
        if (down and signed.startswith("+")) or (not down and signed.startswith("-")):
            return None
        value = Decimal(signed).copy_abs().normalize()
        rate = ("-" if down else "+") + str(value)
        period = change["period"] or change["english"] or ""
        period = "24h" if "24" in period else "intraday" if period else "unspecified"
    fields = (PRICE_MARKET_ASSETS[move["asset"]], crossing, str(price), currency, period, rate)
    return {"fingerprint": digest("price-crossing:" + "|".join(fields)),
            "source": digest("source:" + normalize(article.source)), "published": article.published}


def transfer_fingerprint(article):
    title = strip_source_prefix(article.title, article.source).strip(" .。!！")
    if len(title) > 200:
        return None
    title = TRANSFER_REPORTER.sub("", title, count=1)
    miner = TRANSFER_MINER.match(title)
    actor = "miner:" + miner["year"] if miner else ""
    if miner:
        title = title[miner.end():]
    title = TRANSFER_COMPLETED.sub("", title, count=1)
    transfer = (TRANSFER_QUANTITY_FIRST.match(title) or TRANSFER_ASSET_FIRST.match(title)
                or TRANSFER_ACTION_FIRST.match(title))
    if not transfer:
        return None
    valuation = TRANSFER_VALUE.fullmatch(title[transfer.end():])
    if not valuation or not (valuation["dollar"] or valuation["currency"]):
        return None
    quantity, amount = (value.replace(",", "") for value in (transfer["quantity"], valuation["amount"]))
    if max(len(quantity), len(amount)) > 16:
        return None
    coins = Decimal(quantity).normalize()
    scale = {"万": 10_000, "亿": 100_000_000, "m": 1_000_000, "million": 1_000_000,
             "b": 1_000_000_000, "billion": 1_000_000_000}.get(valuation["scale"], 1)
    value_usd = (Decimal(amount) * scale).normalize()
    if coins <= 0 or value_usd <= 0:
        return None
    asset = PRICE_MARKET_ASSETS[transfer["asset"]]
    return {"fingerprint": digest(f"on-chain-transfer:{actor}|{asset}|{coins}|{value_usd}"),
            "source": digest("source:" + normalize(article.source)), "published": article.published}


def whale_alert_transfer_fingerprint(article):
    if not article.whale_transaction or len(article.title) > 240:
        return None
    transfer = WHALE_TRANSFER_TITLE.fullmatch(normalize(article.title))
    if not transfer:
        return None
    sender, recipient = (" ".join(transfer[key].split()).lstrip("#") for key in ("sender", "recipient"))
    # Without a named endpoint, repeated quantities alone are too weak a signal.
    if all(UNKNOWN_WALLET.fullmatch(value) for value in (sender, recipient)):
        return None
    quantity = transfer["quantity"].replace(",", "")
    if len(quantity) > 20 or Decimal(quantity) <= 0:
        return None
    network, _ = article.whale_transaction
    fingerprint = "|".join((network, transfer["asset"], str(Decimal(quantity).normalize()), sender, recipient))
    return {"kind": "whale_alert_transfer", "fingerprint": digest("whale-alert-transfer:" + fingerprint),
            "source": digest("source:" + normalize(article.source)), "published": article.published}


def market_event_fingerprint(article):
    whale = whale_alert_transfer_fingerprint(article)
    if whale:
        return whale
    price = price_move_fingerprint(article)
    if price:
        return {**price, "kind": "price"}
    transfer = transfer_fingerprint(article)
    return {**transfer, "kind": "transfer"} if transfer else None


def same_market_event(left, right):
    return (left["kind"] == right["kind"] and left["fingerprint"] == right["fingerprint"]
            and (left["kind"] == "whale_alert_transfer" or left["source"] != right["source"])
            and abs(left["published"] - right["published"]) <= MARKET_EVENT_WINDOWS[left["kind"]])


def valid_market_fingerprint(value):
    return (isinstance(value, dict) and value.keys() == {"fingerprint", "source", "published"}
            and type(value["published"]) is int
            and all(isinstance(value[key], str) and DIGEST.fullmatch(value[key]) for key in ("fingerprint", "source")))


def valid_market_event(value):
    return (isinstance(value, dict) and isinstance(value.get("kind"), str)
            and value["kind"] in MARKET_EVENT_WINDOWS
            and valid_market_fingerprint({key: item for key, item in value.items() if key != "kind"}))


def group_news(candidates):
    groups = []
    for article, keywords in candidates:
        keys, headline = set(article_keys(article)), headline_key(article)
        headlines = {headline: [article.published]} if headline else {}
        body = None if article.event_key else short_news_body(article)
        market_event = None if article.event_key else market_event_fingerprint(article)
        whale_posts = {article.link} if article.whale_transaction else set()
        item = NewsGroup(article, keys, headlines, {article.source}, keywords, body=body,
                         market_event=market_event, whale_posts=whale_posts)
        matches = [group for group in groups if keys & group.keys
                   or recent_headline(group.headlines, headline, article.published)]
        if not matches:
            # Compare the first report only to avoid chaining separate events across time.
            for group in groups:
                if market_event and group.market_event and same_market_event(group.market_event, market_event):
                    group.market_repeats[market_event["kind"]] += article.source not in group.sources
                elif body and group.body and same_short_news(group.body, body):
                    group.body_repeats += article.source not in group.sources
                else:
                    continue
                group.absorb(item)
                break
            else:
                groups.append(item)
            continue
        first = matches[0]
        first.absorb(item)
        for other in matches[1:]:
            first.absorb(other)
            groups.remove(other)
    return groups


@contextmanager
def state_lock(path):
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.with_suffix(path.suffix + ".lock").open("a+b") as lock:
        lock.seek(0)
        try:
            if os.name == "nt":
                import msvcrt
                msvcrt.locking(lock.fileno(), msvcrt.LK_NBLCK, 1)
            else:
                import fcntl
                fcntl.flock(lock.fileno(), fcntl.LOCK_EX | fcntl.LOCK_NB)
        except OSError:
            raise ValueError("无法锁定状态文件，可能已有一轮运行在使用它") from None
        yield  # 关闭文件时，操作系统会释放文件锁。


def read_state(path):
    if not path.exists():
        return {"version": 1, "feeds": {}, "records": []}
    if path.stat().st_size > MAX_STATE_BYTES:
        raise ValueError("状态文件超过 2 MiB，请检查文件")
    with path.open(encoding="utf-8") as f:
        state = json.load(f)
    if not isinstance(state, dict) or state.get("version") != 1:
        raise ValueError("状态文件版本无效，已停止推送以避免重复")
    feeds, records = state.get("feeds"), state.get("records")
    if not isinstance(feeds, dict) or not isinstance(records, list):
        raise ValueError("状态文件结构无效，已停止推送以避免重复")
    if any(not DIGEST.fullmatch(k) or type(v) is not int for k, v in feeds.items()):
        raise ValueError("状态文件的源记录无效")
    for record in records:
        if (not isinstance(record, dict) or type(record.get("at")) is not int
                or not isinstance(record.get("keys"), list) or not 1 <= len(record["keys"]) <= MAX_RECORD_KEYS
                or not all(isinstance(k, str) and DIGEST.fullmatch(k) for k in record["keys"])
                or record.get("status") not in ("sent", "uncertain")):
            raise ValueError("状态文件的推送记录无效，已停止推送以避免重复")
        if "headline" in record and (not isinstance(record["headline"], str)
                                     or not DIGEST.fullmatch(record["headline"])
                                     or type(record.get("published")) is not int):
            raise ValueError("状态文件的标题指纹无效")
        if "body" in record and not valid_body_receipt(record["body"]):
            raise ValueError("状态文件的正文指纹无效")
        if "price_move" in record and not valid_market_fingerprint(record["price_move"]):
            raise ValueError("状态文件的旧版价格事件指纹无效")
        if "market_event" in record and not valid_market_event(record["market_event"]):
            raise ValueError("状态文件的行情事件指纹无效")
    queue = state.get("telegram_cleanup", [])
    if not isinstance(queue, list) or not all(valid_cleanup_receipt(item) for item in queue):
        raise ValueError("Telegram 清理队列无效")
    return state


def prune(state, now):
    if "telegram_cleanup" in state:
        state["telegram_cleanup"] = [item for item in state["telegram_cleanup"]
                                     if -300 <= now - item["sent_at"] < TELEGRAM_DELETE_WINDOW]
    current = (record for record in state["records"] if record["at"] >= now - KEEP_SECONDS)
    records = sorted(current, key=lambda record: record["at"])[-MAX_RECORDS:]
    # Reserve room for metadata and keep the stored file below the read limit.
    budget = MAX_STATE_BYTES - len(json.dumps(state["feeds"], ensure_ascii=True)) - 256
    budget -= len(json.dumps(state.get("telegram_cleanup", []), ensure_ascii=True))
    for index in range(len(records) - 1, -1, -1):
        record = records[index]
        budget -= len(record["keys"]) * 67 + 180
        for key in ("body", "price_move", "market_event"):
            if key in record:
                budget -= len(json.dumps(record[key], ensure_ascii=True)) + len(key) + 8
        if budget < 0:
            records = records[index + 1:]
            break
    state["records"] = records


def save_state(path, state):
    prune(state, int(time.time()))
    # 同目录临时文件加原子替换，避免突然退出留下半份 JSON。
    fd, temp = tempfile.mkstemp(dir=path.parent, prefix=".sent-", suffix=".tmp")
    try:
        with os.fdopen(fd, "w", encoding="utf-8", newline="\n") as f:
            json.dump(state, f, ensure_ascii=True, separators=(",", ":"), sort_keys=True)
            f.write("\n")
            f.flush()
            os.fsync(f.fileno())
        os.replace(temp, path)
    finally:
        Path(temp).unlink(missing_ok=True)


def telegram_text(group, matcher):
    article = group.first
    when = datetime.fromtimestamp(article.published, BEIJING).strftime("%Y-%m-%d %H:%M:%S（北京时间）")
    label = "原文" if article.has_article_link else "来源栏目"
    matched = [word for word, _ in matcher if word in group.keywords]
    matched.extend(sorted(group.keywords.difference(matched)))
    keywords = "、".join(matched)[:500]
    repeats = group.repeat_count
    return (f"{article.source}\n{article.title[:500]}\n发布时间 {when}\n{label} {article.link}"
            f"\n关键词 {keywords}｜重复次数 {repeats}")


def send_telegram_text(session, token, chat_id, text, topic_id=None):
    body = {"chat_id": chat_id, "text": text, "link_preview_options": {"is_disabled": True}}
    if topic_id is not None:
        body["message_thread_id"] = topic_id
    for attempt in range(ATTEMPTS):
        try:
            response = session.post(
                f"https://api.telegram.org/bot{token}/sendMessage",
                json=body, timeout=TIMEOUT, allow_redirects=False,
            )
            with response:
                status = response.status_code
                try:
                    payload = response.json()
                except ValueError:
                    payload = {}
                if not isinstance(payload, dict):
                    payload = {}
                if status == 200 and payload.get("ok") is True:
                    return payload.get("result")
                if status == 429 or payload.get("error_code") == 429:
                    params = payload.get("parameters")
                    raw = params.get("retry_after") if isinstance(params, dict) else None
                    delay = retry_after(raw) if raw is not None else retry_after(response.headers.get("Retry-After"))
                    delay = delay if delay is not None else float(2 ** attempt)
                    if attempt + 1 == ATTEMPTS or delay > 30:
                        raise DeliveryError("Telegram 限流，留待下一轮", stop=True)
                    LOG.warning("Telegram 限流，等待 %.1f 秒后重试", delay)
                    time.sleep(delay)
                    continue
                if (status == 200 and payload.get("ok") is not False) or status >= 500:
                    raise DeliveryError(f"Telegram 返回 HTTP {status}，送达状态未知", uncertain=True, stop=True)
                if topic_id is not None and status == 400:
                    raise DeliveryError("Telegram 拒绝话题推送（HTTP 400），请核对群组、话题 ID 和话题状态", stop=True)
                raise DeliveryError(f"Telegram 拒绝请求（HTTP {status}）", stop=True)
        except requests.exceptions.ConnectTimeout:
            if attempt + 1 == ATTEMPTS:
                raise DeliveryError("Telegram 连接超时，留待下一轮", stop=True) from None
            LOG.warning("Telegram 尚未建立连接，正在重试")
            time.sleep(2 ** attempt)
        except requests.RequestException as error:
            # 读超时或连接中断发生时，请求可能已被接收，重试可能导致重复。
            raise DeliveryError(f"Telegram {type(error).__name__}，送达状态未知", uncertain=True, stop=True) from None


def telegram_query(session, token, method, params=None):
    # Telegram 方法名只来自本地常量。禁用重定向并隐藏异常正文和完整请求地址。
    try:
        with session.post(
            f"https://api.telegram.org/bot{token}/{method}",
            json=params or {}, timeout=TIMEOUT, allow_redirects=False,
        ) as response:
            status = response.status_code
            if status == 409 and method == "getUpdates":
                raise DeliveryError("Telegram 更新接口返回冲突，请查看机器人是否已使用 Webhook 或在其他程序轮询")
            if status != 200:
                raise DeliveryError(f"Telegram {method} 返回 HTTP {status}")
            payload = response.json()
    except (requests.RequestException, ValueError) as error:
        raise DeliveryError(f"Telegram {method} 失败（{type(error).__name__}）") from None
    if not isinstance(payload, dict) or payload.get("ok") is not True or "result" not in payload:
        raise DeliveryError(f"Telegram {method} 未返回有效结果")
    return payload["result"]


def valid_cleanup_receipt(item):
    fields = {"bot_id", "chat_id", "message_id", "sent_at"}
    return (isinstance(item, dict) and item.keys() == fields
            and all(type(value) is int and abs(value) < 2 ** 63 for value in item.values())
            and item["bot_id"] > 0 and item["chat_id"] < 0
            and item["message_id"] > 0 and item["sent_at"] > 0)


def remember_own_news(state, token, target_chat, sent):
    if not isinstance(sent, dict):
        return False
    sender, chat = sent.get("from"), sent.get("chat")
    if (not isinstance(sender, dict) or sender.get("is_bot") is not True
            or not isinstance(chat, dict) or chat.get("type") not in ("group", "supergroup")):
        return False
    if target_chat.startswith("@"):
        if ("@" + str(chat.get("username", ""))).casefold() != target_chat.casefold():
            return False
    elif str(chat.get("id")) != target_chat:
        return False
    receipt = {"bot_id": sender.get("id"), "chat_id": chat.get("id"),
               "message_id": sent.get("message_id"), "sent_at": sent.get("date")}
    if (not valid_cleanup_receipt(receipt) or str(receipt["bot_id"]) != token.partition(":")[0]
            or receipt["sent_at"] > int(time.time()) + 300):
        return False
    state.setdefault("telegram_cleanup", []).append(receipt)
    return True


def delete_own_news(session, token, target_chat, state, now, retention_hours):
    if retention_hours == 0:
        return True
    bot_id = int(token.partition(":")[0])
    queue = state.get("telegram_cleanup", [])
    eligible = [item for item in queue if item["bot_id"] == bot_id
                and retention_hours * 3600 <= now - item["sent_at"] < TELEGRAM_DELETE_WINDOW]
    if not eligible:
        return True

    processed = set()
    completed = True
    try:
        if target_chat.startswith("@"):
            chat = telegram_query(session, token, "getChat", {"chat_id": target_chat})
            if not isinstance(chat, dict) or type(chat.get("id")) is not int:
                raise DeliveryError("无法确认 Telegram 清理目标")
            chat_id = chat["id"]
        else:
            chat_id = int(target_chat)
        own_due = sorted((item for item in eligible if item["chat_id"] == chat_id),
                         key=lambda item: item["sent_at"])
        message_ids = list(dict.fromkeys(item["message_id"] for item in own_due))[:TELEGRAM_DELETE_PER_RUN]
        for start in range(0, len(message_ids), TELEGRAM_DELETE_BATCH):
            batch = message_ids[start:start + TELEGRAM_DELETE_BATCH]
            result = telegram_query(session, token, "deleteMessages",
                                    {"chat_id": chat_id, "message_ids": batch})
            if result is not True:
                raise DeliveryError("Telegram 未确认清理请求")
            processed.update(batch)
    except DeliveryError:
        completed = False
        LOG.warning("群清理失败｜未确认的消息留待下轮重试", extra={"public_summary": True})

    if processed:
        state["telegram_cleanup"] = [item for item in queue if not (
            item["bot_id"] == bot_id and item["chat_id"] == chat_id and item["message_id"] in processed)]
        LOG.info("群清理｜已处理机器人消息 %d 条", len(processed), extra={"public_summary": True})
    return completed


def discover_group(session, token, username):
    if not isinstance(username, str) or not re.fullmatch(r"[A-Za-z0-9_]+", username):
        raise DeliveryError("未能读取 Bot 用户名")
    command = f"/newscheck@{username}"
    # 不传 offset，既不确认也不丢弃其他程序的更新，只匹配目标群主动发送的命令。
    updates = telegram_query(session, token, "getUpdates", {"limit": 100, "timeout": 0})
    if not isinstance(updates, list):
        raise DeliveryError("Telegram getUpdates 未返回更新列表")
    group_ids = set()
    topic_ids = set()
    for update in updates:
        message = update.get("message") or {}
        chat = message.get("chat") or {}
        date = message.get("date")
        value = message.get("text") or ""
        if (chat.get("type") in ("group", "supergroup") and type(chat.get("id")) is int
                and type(date) is int and -60 <= time.time() - date <= 600
                and value.strip().casefold() == command.casefold()):
            group_ids.add(chat["id"])
            topic = message.get("message_thread_id") if message.get("is_topic_message") is True else None
            topic_ids.add(topic if type(topic) is int and topic > 0 else None)
    if len(group_ids) > 1:
        raise DeliveryError("多个群在近 10 分钟内发送了测试命令，无法确认唯一群组")
    if not group_ids:
        LOG.info("请在目标群发送 %s，再运行一次 --find-chat。", command)
        return 1
    # 仅在本地交互终端显示 ID，Actions 中禁用此模式。
    print(f"CHAT_ID={group_ids.pop()}")
    if len(topic_ids) == 1 and None not in topic_ids:
        print(f"TELEGRAM_TOPIC_ID={topic_ids.pop()}")
    elif len(topic_ids) > 1:
        LOG.info("发现多个话题中的测试命令，请使用目标话题的链接确认话题 ID。")
    return 0


def diagnose_telegram(args, token, chat_id, topic_id=None):
    with requests.Session() as session:
        bot = telegram_query(session, token, "getMe")
        if not isinstance(bot, dict) or type(bot.get("id")) is not int or bot.get("is_bot") is not True:
            raise DeliveryError("Telegram 凭据未通过 Bot 身份检查")
        if args.find_chat:
            return discover_group(session, token, bot.get("username"))
        chat = telegram_query(session, token, "getChat", {"chat_id": chat_id})
        if not isinstance(chat, dict) or chat.get("type") not in ("group", "supergroup") or type(chat.get("id")) is not int:
            raise DeliveryError("测试目标须为 Telegram 群组或超级群组")
        if topic_id is not None and chat.get("is_forum") is not True:
            raise DeliveryError("已配置 TELEGRAM_TOPIC_ID，目标群组需要开启话题功能")
        member = telegram_query(session, token, "getChatMember", {"chat_id": chat["id"], "user_id": bot["id"]})
        if not isinstance(member, dict):
            raise DeliveryError("无法核实 Bot 在目标群组的成员状态")
        status = member.get("status")
        permissions = chat.get("permissions") or {}
        allowed = (
            status in ("creator", "administrator")
            or (status == "member" and permissions.get("can_send_messages") is not False)
            or (status == "restricted" and member.get("is_member") is True
                and member.get("can_send_messages") is True)
        )
        if not allowed:
            raise DeliveryError("Bot 未加入目标群，或群权限禁止它发送文字")
        LOG.info("Telegram 检查通过｜Bot 身份、目标群和发言权限正常")
        if args.probe_topic:
            # Telegram validates the target for this transient action without posting a message.
            result = telegram_query(session, token, "sendChatAction", {
                "chat_id": chat["id"], "message_thread_id": topic_id, "action": "typing",
            })
            if result is not True:
                raise DeliveryError("Telegram 未确认目标话题连通")
            LOG.info("BC 话题探测通过｜无消息发送", extra={"public_summary": True})
        if args.test_telegram:
            send_telegram_text(session, token, chat["id"], "Git-TG.NEWS 连通性测试｜这是一条测试消息。",
                               topic_id=topic_id)
            LOG.info("Telegram 已确认接收 1 条测试消息")
    return 0


def restore_whale_alert_history(candidates, records, delivered_events):
    # Recover identities for messages sent before the structured Whale Alert rule existed.
    # Match the old Telegram post URL exactly, then anchor the window to its original send entry.
    whale_articles = [article for article, _ in candidates if article.whale_transaction]
    if not whale_articles:
        return
    legacy_keys = {key: record for record in reversed(records) if "market_event" not in record
                   for key in record["keys"]}
    for article in sorted(whale_articles, key=lambda item: item.published):
        event = whale_alert_transfer_fingerprint(article)
        prior = legacy_keys.get(article_keys(article)[0])
        if event and prior is not None and "market_event" not in prior:
            event["published"] = prior.get("published", article.published)
            earlier = delivered_events.setdefault(event["fingerprint"], [])
            anchor = next((known for known in earlier if same_market_event(known, event)), None)
            prior["market_event"] = anchor or event
            if anchor is None:
                earlier.append(event)


def run(args, token, chat_id, topic_id=None):
    feeds, matches, backfill, age, limit, retention = read_config(args.config)
    now = int(time.time())
    state = read_state(args.state)
    original = json.dumps(state, sort_keys=True)
    queued_before = len(state.get("telegram_cleanup", []))
    prune(state, now)
    cleanup_ok = True
    if not args.dry_run and retention:
        dropped = queued_before - len(state.get("telegram_cleanup", []))
        if dropped:
            LOG.warning("群清理｜%d 条记录已超出 Telegram 删除时限", dropped,
                        extra={"public_summary": True})
        if state.get("telegram_cleanup"):
            with requests.Session() as cleanup_session:
                cleanup_ok = delete_own_news(cleanup_session, token, chat_id, state, now, retention)
    seen = {key for record in state["records"] for key in record["keys"]}
    delivered_headlines = {}
    delivered_bodies = {}
    delivered_events = {}
    for record in state["records"]:
        if record.get("headline"):
            delivered_headlines.setdefault(record["headline"], []).append(record["published"])
        if record.get("body"):
            body = record["body"]
            delivered_bodies.setdefault(body["fingerprint"], []).append(body)
        event = record.get("market_event")
        if event is None and "price_move" in record:
            # Existing private records still use the previous price-only format.
            event = {**record["price_move"], "kind": "price"}
        if event:
            delivered_events.setdefault(event["fingerprint"], []).append(event)
    candidates = []
    available = 0
    failed_sources = []

    # 按实际收到各源响应的顺序收集，完成时间相同时按配置顺序。
    def receive(item):
        index, feed = item
        articles = fetch_feed(feed)
        return time.monotonic(), index, feed, articles

    with ThreadPoolExecutor(max_workers=min(4, len(feeds))) as executor:
        responses = sorted(executor.map(receive, enumerate(feeds, start=1)), key=lambda row: row[:2])
        for _, index, feed, articles in responses:
            if articles is None:
                failed_sources.append(str(index))
                continue
            available += 1
            identity = digest(feed.url)
            new_feed = identity not in state["feeds"]
            if new_feed and not args.dry_run:
                state["feeds"][identity] = now - backfill * 60
                if backfill == 0:
                    LOG.info("%s｜首次运行，已建立基线", feed.name)
                    continue
            floor = max(now - age * 3600, state["feeds"].get(identity, 0))
            for article in articles:
                if not floor <= article.published <= now + 3600:
                    continue
                text = normalize(article.title + " " + article.summary)
                keywords = {word for word, pattern in (*matches, *feed.extra_keywords) if pattern.search(text)}
                if keywords:
                    candidates.append((article, keywords))

    restore_whale_alert_history(candidates, state["records"], delivered_events)

    if failed_sources:
        LOG.warning("订阅源读取失败｜配置序号 %s", "、".join(failed_sources),
                    extra={"public_summary": True})
    if not args.dry_run and json.dumps(state, sort_keys=True) != original:
        save_state(args.state, state)
    published_count, failed_count, repeats = 0, 0, 0
    body_merges = body_history_skips = whale_merges = 0
    event_merges, event_history_skips = Counter(), Counter()
    next_send = 0.0
    with requests.Session() as session:
        groups = group_news(candidates)
        for group in sorted(groups, key=lambda g: g.first.published):
            article = group.first
            if seen & group.keys or any(recent_headline(delivered_headlines, key, stamp)
                                        for key, stamps in group.headlines.items() for stamp in stamps):
                continue
            if group.market_event:
                earlier = delivered_events.get(group.market_event["fingerprint"], ())
                if any(same_market_event(previous, group.market_event) for previous in earlier):
                    event_history_skips[group.market_event["kind"]] += 1
                    continue
            if group.body:
                current_body = group.body.receipt
                if any(compatible_body(previous, current_body)
                       for previous in delivered_bodies.get(current_body["fingerprint"], ())):
                    body_history_skips += 1
                    continue
            message = telegram_text(group, matches)
            if args.dry_run:
                LOG.info("预览｜%s", message.replace("\n", "｜"))
                published_count += 1
                repeats += group.repeat_count
                whale_merges += max(0, len(group.whale_posts) - 1)
                body_merges += group.body_repeats
                event_merges.update(group.market_repeats)
                continue

            if published_count >= limit:
                LOG.info("已达到每轮推送上限 %d｜剩余消息将在后续轮次重新筛选", limit,
                         extra={"public_summary": True})
                break

            delay = next_send - time.monotonic()
            if delay > 0:
                time.sleep(delay)
            primary_keys = article_keys(article)
            keys = primary_keys + sorted(group.keys.difference(primary_keys))
            record = {"keys": keys[:MAX_RECORD_KEYS], "at": int(time.time()), "status": "uncertain"}
            headline = headline_key(article)
            if headline:
                record.update(headline=headline, published=article.published)
            if group.body:
                record["body"] = group.body.receipt
            if group.market_event:
                record["market_event"] = group.market_event
            # 发送前先落盘。进程中断后优先避免二次发送同一条消息。
            state["records"].append(record)
            save_state(args.state, state)
            try:
                sent = send_telegram_text(session, token, chat_id, message, topic_id=topic_id)
            except DeliveryError as error:
                if not error.uncertain:
                    state["records"].remove(record)
                    save_state(args.state, state)
                if topic_id is not None:
                    LOG.error("Telegram 话题推送失败｜%s", error, extra={"public_summary": True})
                else:
                    LOG.error("%s｜%s", article.source, error)
                failed_count += 1
                if error.stop:
                    break
            else:
                record["status"] = "sent"
                if retention and not remember_own_news(state, token, chat_id, sent):
                    LOG.warning("群清理｜无法验证本条消息的发送者或消息 ID",
                                extra={"public_summary": True})
                save_state(args.state, state)
                next_send = time.monotonic() + 1.0
                published_count += 1
                repeats += group.repeat_count
                whale_merges += max(0, len(group.whale_posts) - 1)
                body_merges += group.body_repeats
                event_merges.update(group.market_repeats)
                LOG.info("已推送｜%s｜%s", article.source, article.title[:140])

    LOG.info("本轮结束｜可用订阅源 %d/%d｜%s %d｜合并跨源重复 %d｜正文合并 %d｜正文跨轮跳过 %d｜"
             "价格事件合并 %d｜价格事件跨轮跳过 %d｜转账事件合并 %d｜转账事件跨轮跳过 %d｜Whale Alert 合并 %d｜Whale Alert 跨轮跳过 %d｜推送异常 %d｜状态记录 %d",
             available, len(feeds), "预览" if args.dry_run else "已推送",
             published_count, repeats, body_merges, body_history_skips, event_merges["price"], event_history_skips["price"],
             event_merges["transfer"], event_history_skips["transfer"], whale_merges,
             event_history_skips["whale_alert_transfer"], failed_count, len(state["records"]),
             extra={"public_summary": True})
    return 1 if not available or failed_count or not cleanup_ok else 0


def main():
    parser = argparse.ArgumentParser(description="Git-TG.NEWS 财经快讯归集")
    parser.add_argument("--config", type=Path, default=ROOT / "config.json", help="RSS 与关键词配置")
    parser.add_argument("--state", type=Path, default=ROOT / ".state" / "sent_ids.json", help="去重状态文件")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--dry-run", action="store_true", help="预览匹配项，跳过推送与状态写入")
    mode.add_argument("--find-chat", action="store_true", help="在本地核对测试命令，获取群和话题 ID")
    mode.add_argument("--check-telegram", action="store_true", help="只读检查 Bot、目标群和发言权限")
    mode.add_argument("--probe-topic", action="store_true", help="验证指定话题，仅发送短暂输入状态")
    mode.add_argument("--test-telegram", action="store_true", help="向配置的 Telegram 群或话题发送一条测试消息")
    parser.add_argument("--summaries-only", action="store_true", help="公开运行仅显示汇总和脱敏诊断")
    args = parser.parse_args()

    logging.basicConfig(level=logging.INFO, format="%(asctime)s %(levelname)s %(message)s", datefmt="%H:%M:%S")
    if args.summaries_only:
        LOG.addFilter(lambda record: getattr(record, "public_summary", False))
    on_actions = os.environ.get("GITHUB_ACTIONS") == "true"
    if args.find_chat and on_actions:
        LOG.error("--find-chat 只可在本地终端使用", extra={"public_summary": True})
        return 2
    if not on_actions and not args.dry_run:
        load_dotenv(ROOT / ".env", override=False, encoding="utf-8-sig")
    BOT_TOKEN = os.environ.get("BOT_TOKEN")
    CHAT_ID = os.environ.get("CHAT_ID")
    token, chat_id = (BOT_TOKEN or "").strip(), (CHAT_ID or "").strip()
    if not args.dry_run and not re.fullmatch(r"[0-9]+:[A-Za-z0-9_-]+", token):
        LOG.error("BOT_TOKEN 缺失或格式有误", extra={"public_summary": True})
        return 2
    if not (args.dry_run or args.find_chat) and not re.fullmatch(r"-?[0-9]+|@[A-Za-z0-9_]+", chat_id):
        LOG.error("CHAT_ID 缺失或格式有误", extra={"public_summary": True})
        return 2
    topic_id = None
    if not (args.dry_run or args.find_chat):
        topic = (os.environ.get("TELEGRAM_TOPIC_ID") or "").strip()
        if topic:
            if not re.fullmatch(r"[1-9][0-9]{0,9}", topic) or int(topic) >= 2 ** 31:
                LOG.error("TELEGRAM_TOPIC_ID 必须是有效的正整数", extra={"public_summary": True})
                return 2
            topic_id = int(topic)
    if args.probe_topic and (topic_id is None or topic_id == 1):
        LOG.error("话题探测必须指定非通用话题", extra={"public_summary": True})
        return 2
    try:
        if args.find_chat or args.check_telegram or args.probe_topic or args.test_telegram:
            return diagnose_telegram(args, token, chat_id, topic_id=topic_id)
        with nullcontext() if args.dry_run else state_lock(args.state):
            return run(args, token, chat_id, topic_id=topic_id)
    except DeliveryError as error:
        LOG.error("%s", error, extra={"public_summary": True})
        return 1
    except (OSError, ValueError) as error:
        if args.summaries_only:
            LOG.error("读取配置或状态失败｜%s", type(error).__name__, extra={"public_summary": True})
        else:
            LOG.error("运行中止｜%s", str(error).replace(token, "[已隐藏]") if token else str(error))
        return 2
    except Exception as error:
        LOG.error("未预期的错误｜%s", type(error).__name__, extra={"public_summary": True})
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
