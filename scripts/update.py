#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
影视仓接口自动抓取 + 聚合
=========================
流程：
  1. 抓取 https://yinghezhinan.com/yingshicang-jiekou/ 页面
  2. 解析页面中所有 ``div.code-body`` 条目，提取：名称 / 描述 / 分享者 / 接口地址 / 是否隐藏
  3. 逐个地址抓取配置（自动做中文域名 punycode 转换、容错解析、重试）
  4. 校验返回内容类型：单仓配置（含 sites/lives/parses…）或多仓订阅（含 urls 数组）
     多仓会向下展开一层子仓，把子仓里的 sites 一起纳入聚合
  5. 输出：
       output/tvbox.json        聚合后的单仓配置（← 主要产物，可直接填进影视仓）
       output/subscription.json 多仓订阅（urls 指向本仓库 output/sources/*.json）
       output/sources.json      抓取清单 + 每个源的状态
       output/status.json       本次运行状态
       output/shield.json       shields.io 徽章
       output/sources/<id>.json 每个可用源的原样配置
  6. 回写 README 状态表

环境变量（均可选）：
  GITHUB_REPOSITORY / REPO   Actions 自动注入，用于拼出指向本仓库 raw 的订阅地址
  RAW_BASE                   自定义 raw 前缀，默认 https://raw.githubusercontent.com/<repo>/main
  PAGE_URL                   覆盖配置里的抓取页面
  INCLUDE_HIDDEN             1/true 时也抓取页面中被隐藏（display:none）的条目
  EXCLUDE_NAMES              排除的接口名称，逗号分隔
  EXCLUDE_URLS               排除的地址片段，逗号分隔
  EXCLUDE_KEYWORDS           排除的关键词（名称/描述/地址模糊匹配）
  EXCLUDE_MODE               skip（默认，完全不抓）/ no_merge（抓取但不合并进单仓）
  MAX_RUN_SECONDS            单次运行时间预算
  max_sites 等参数见 config/config.json

排除源也可以不改配置、直接在命令行给：
  python scripts/update.py --exclude 小虎斑,宝盒
  python scripts/update.py --exclude 菜妮丝 --exclude-mode no_merge
  python scripts/update.py --exclude-url kstore.vip
"""

from __future__ import annotations

import base64
import datetime
import hashlib
import json
import os
import re
import sys
import time
import urllib.parse

import requests
from bs4 import BeautifulSoup, Tag

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
CONFIG_FILE = os.path.join(ROOT, "config", "config.json")
OUTPUT_DIR = os.path.join(ROOT, "output")
SOURCES_DIR = os.path.join(OUTPUT_DIR, "sources")
README_PATH = os.path.join(ROOT, "README.md")

DEFAULT_REPO = "YOUR_USERNAME/tvbox-ysc-aggregator"
DEFAULT_PAGE = "https://yinghezhinan.com/yingshicang-jiekou/"

# 请求身份组合：这类接口大多按客户端 UA 分流——
# 桌面浏览器 UA 常被下发"解密页/404 引导页"，模拟播放器反而能拿到真配置；
# kstore 系还需要带上自己域名的 Referer 才不返 403。
UA_PROFILES = [
    ("okhttp/3.15", True),
    ("Dalvik/2.1.0 (Linux; U; Android 11; M2007J3SC Build/RKQ1.200826.002)", True),
    (
        "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
        "(KHTML, like Gecko) Chrome/124.0.0.0 Safari/537.36",
        False,
    ),
]

BASE64_CHARS = set(b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/=")

# 判定"单仓配置"的顶层字段
SINGLE_KEYS = ("sites", "spiders", "lives", "parses", "store", "exts", "flags", "doh", "rules")

# 聚合时从各源合并的列表字段
MERGE_LIST_FIELDS = ("lives", "parses", "doh", "rules", "flags")

STATUS_START = "<!-- STATUS_START -->"
STATUS_END = "<!-- STATUS_END -->"


# --------------------------------------------------------------------------- #
# 基础工具
# --------------------------------------------------------------------------- #
def log(msg: str) -> None:
    print(msg, flush=True)


def idn_encode(url: str) -> str:
    """把 URL 里的中文域名转成 punycode，否则 requests 会直接抛 DNS 错误。

    http://www.饭太硬.net/tv -> http://www.xn--sss604efuw.net/tv
    """
    url = url.strip()
    try:
        parts = urllib.parse.urlsplit(url)
        host = parts.hostname or ""
        if not host:
            return url
        ascii_host = host.encode("idna").decode("ascii") if not host.isascii() else host
        netloc = ascii_host + (f":{parts.port}" if parts.port else "")
        return urllib.parse.urlunsplit(
            (parts.scheme, netloc, parts.path, parts.query, parts.fragment)
        )
    except Exception:
        return url


def strip_js_comments(text: str) -> str:
    """去掉 JSON 前后的 // 注释行（不少接口会在文件头写免责声明）。"""
    lines = []
    in_block = False
    for line in text.splitlines():
        s = line.strip()
        if s.startswith("/*"):
            in_block = True
        if in_block:
            if "*/" in s:
                in_block = False
            continue
        if s.startswith("//"):
            continue
        lines.append(line)
    return "\n".join(lines)


def drop_trailing_commas(text: str) -> str:
    """去掉对象/数组末尾多余逗号（只在字符串外生效）。"""
    out = []
    in_str = False
    escape = False
    i = 0
    n = len(text)
    while i < n:
        ch = text[i]
        if in_str:
            out.append(ch)
            if escape:
                escape = False
            elif ch == "\\":
                escape = True
            elif ch == '"':
                in_str = False
            i += 1
            continue
        if ch == '"':
            in_str = True
            out.append(ch)
            i += 1
            continue
        if ch == ",":
            j = i + 1
            while j < n and text[j] in " \t\r\n":
                j += 1
            if j < n and text[j] in "}]":
                i += 1  # 跳过这个逗号
                continue
        out.append(ch)
        i += 1
    return "".join(out)


def parse_json_lenient(text: str):
    """宽容解析 JSON：去 BOM、去注释、去尾逗号，兼容"多段 JSON 拼接"的接口。"""
    text = (text or "").lstrip("\ufeff").strip()
    if not text:
        raise ValueError("响应为空")
    text = strip_js_comments(text)
    for candidate in (text, drop_trailing_commas(text)):
        try:
            return json.loads(candidate, strict=False)
        except json.JSONDecodeError:
            pass
    decoder = json.JSONDecoder(strict=False)
    start = text.find("{")
    if start < 0:
        raise ValueError("响应不是 JSON")
    obj, _ = decoder.raw_decode(drop_trailing_commas(text[start:]))
    return obj


def extract_carried_json(raw: bytes) -> dict | None:
    """从"图片型配置"里取回 JSON。

    不少接口把配置 base64 后拼在图片（.jpg/.webp/.png）末尾，用来绕过审查和爬虫，
    这里从尾部倒着扫出最长的 base64 段再解码。
    """
    i = len(raw) - 1
    while i >= 0 and (raw[i] in BASE64_CHARS or raw[i] in b"\r\n"):
        i -= 1
    seg = re.sub(rb"[\r\n]", b"", raw[i + 1 :])
    if len(seg) < 400:
        return None
    seg = seg[: len(seg) // 4 * 4]
    try:
        decoded = base64.b64decode(seg).decode("utf-8", "ignore")
    except Exception:
        return None
    try:
        data = parse_json_lenient(decoded)
    except Exception:
        return None
    return data if classify(data) else None


def classify(data) -> str | None:
    """判断返回内容是什么：single（单仓） / multi（多仓） / None（不是配置）。"""
    if isinstance(data, dict):
        if any(k in data for k in SINGLE_KEYS):
            return "single"
        if isinstance(data.get("urls"), list) and data["urls"]:
            return "multi"
        # 其他多仓方言：subs/repos/storeHouse 里放 {name,url|sourceUrl}
        for key in ("subs", "repos", "storeHouse", "sites"):
            v = data.get(key)
            if isinstance(v, list) and v and isinstance(v[0], dict):
                if any(k in v[0] for k in ("url", "sourceUrl")):
                    return "multi"
    return None


def slugify(name: str) -> str:
    """生成可用于文件名的短 slug，中文名保留拼音化不可行，退化为 ascii 片段。"""
    s = re.sub(r"[^0-9a-zA-Z]+", "-", name or "").strip("-").lower()
    return s[:20]


def make_source_id(name: str, url: str) -> str:
    """稳定的源 id：ascii 片段 + url 哈希，页面顺序变化也不会错位。"""
    digest = hashlib.md5(url.encode("utf-8")).hexdigest()[:8]
    prefix = slugify(name) or "src"
    return f"{prefix}-{digest}"


def http_get(
    url: str,
    timeout: int = 15,
    retries: int = 2,
    ua: str = UA_PROFILES[0][0],
    referer: bool = True,
) -> requests.Response:
    """带重试的 GET。超时/连接错误重试，4xx/5xx 直接失败。"""
    target = idn_encode(url)
    headers = {
        "User-Agent": ua,
        "Accept": "application/json,text/plain,*/*",
        "Accept-Language": "zh-CN,zh;q=0.9",
    }
    if referer:
        parts = urllib.parse.urlsplit(target)
        if parts.scheme and parts.netloc:
            headers["Referer"] = f"{parts.scheme}://{parts.netloc}/"

    last_err: Exception | None = None
    for attempt in range(1, retries + 2):
        try:
            resp = requests.get(
                target,
                headers=headers,
                timeout=timeout,
                allow_redirects=True,
            )
            resp.raise_for_status()
            return resp
        except Exception as e:  # noqa: BLE001
            last_err = e
            transient = isinstance(
                e, (requests.exceptions.Timeout, requests.exceptions.ConnectionError)
            )
            if transient and attempt <= retries:
                time.sleep(1.5 * attempt)
                continue
            break
    assert last_err is not None
    raise last_err


# --------------------------------------------------------------------------- #
# 1. 解析页面
# --------------------------------------------------------------------------- #
def is_hidden(el: Tag, stop: Tag) -> bool:
    """元素自身或祖先带 display:none / hidden / d-none 即视为隐藏条目。"""
    node = el
    while isinstance(node, Tag):
        style = (node.get("style") or "").replace(" ", "").lower()
        if "display:none" in style or "visibility:hidden" in style:
            return True
        if node.get("hidden") is not None:
            return True
        if "d-none" in (node.get("class") or []):
            return True
        if node is stop:
            break
        node = node.parent
    return False


def scrape_sources(html: str) -> list[dict]:
    """线性扫描正文，把「名称 / 描述 / 地址」串起来。

    页面结构（两种写法并存，都必须支持）：
        <div class="code-body"><p><strong>名称</strong><br/><em class="text-xs">描述</em></p>
            <p class="copycode"><code>地址</code></p></div>
        <p><strong>名称</strong><br/><em class="text-xs">描述</em></p>
        <p class="copycode"><code>地址</code></p>
    """
    soup = BeautifulSoup(html, "lxml")
    root = soup.select_one("div.panel-body.single") or soup.select_one("div.panel-body") or soup

    items: list[dict] = []
    name: str | None = None
    desc: str | None = None
    thanks: str | None = None

    def take_code(block: Tag, holder: Tag) -> None:
        code = block.select_one("p.copycode code") or block.select_one("code")
        if code is None:
            return
        url = code.get_text(strip=True)
        if not url:
            return
        items.append(
            {
                "name": (name or "").strip() or f"未命名-{len(items) + 1}",
                "desc": (desc or "").strip(),
                "thanks": (thanks or "").strip(),
                "url": url,
                "hidden": is_hidden(holder, root),
            }
        )

    for child in root.children:
        if not isinstance(child, Tag):
            continue
        if child.name == "div":
            # 一个完整的 code-body 卡片
            strong = child.find("strong")
            em = child.find("em", class_="text-xs")
            span = child.find("span", class_="thanks")
            saved = (name, desc, thanks)
            name = strong.get_text(strip=True) if strong else name
            desc = em.get_text(strip=True) if em else None
            thanks = span.get_text(" ", strip=True) if span else None
            take_code(child, child)
            name, desc, thanks = saved
            continue

        if child.name != "p":
            # 标题、分割线等，重置上下文，避免名称串到下一个条目
            if child.name in ("h1", "h2", "h3", "h4", "hr", "table", "blockquote"):
                name = desc = thanks = None
            continue

        classes = child.get("class") or []
        if "copycode" in classes:
            take_code(child, child)
            name = desc = thanks = None
            continue

        strong = child.find("strong")
        if strong is not None:
            name = strong.get_text(strip=True)
        em = child.find("em", class_="text-xs")
        if em is not None:
            desc = em.get_text(strip=True)
        span = child.find("span", class_="thanks")
        if span is not None:
            thanks = span.get_text(" ", strip=True)

    # 同一地址只保留第一次出现（页面里偶尔重复）
    seen: set[str] = set()
    uniq: list[dict] = []
    for it in items:
        if it["url"] in seen:
            continue
        seen.add(it["url"])
        uniq.append(it)
    return uniq


# --------------------------------------------------------------------------- #
# 2. 抓取与校验单个源
# --------------------------------------------------------------------------- #
def decode_text(resp: requests.Response) -> str:
    """按 BOM -> UTF-8 -> GB18030 的顺序解码。

    很多接口的 Content-Type 只写 application/json 不带 charset，
    requests 会退化成 ISO-8859-1，中文全变乱码，所以这里不信任它。
    """
    raw = resp.content
    for enc in ("utf-8-sig", "utf-8", "gb18030"):
        try:
            return raw.decode(enc)
        except UnicodeDecodeError:
            continue
    return raw.decode(resp.apparent_encoding or "utf-8", "replace")


def _looks_binary(resp: requests.Response) -> bool:
    ctype = (resp.headers.get("content-type") or "").lower()
    if ctype.startswith("image/") or "octet-stream" in ctype:
        return True
    head = resp.content[:512]
    return b"\x00" in head or head[:3] in (b"\xff\xd8\xff", b"\x89PN", b"GIF")


def fetch_config(url: str, timeout: int, retries: int) -> tuple[str, dict]:
    """抓取一个地址并校验，返回 (kind, data)。

    依次用不同的客户端身份尝试；每次拿到响应后先按 JSON 解析，
    失败再尝试从"图片型配置"里取回内嵌 JSON。
    """
    last_err: Exception | None = None
    for ua, with_referer in UA_PROFILES:
        try:
            resp = http_get(url, timeout=timeout, retries=retries, ua=ua, referer=with_referer)
        except requests.exceptions.HTTPError as e:
            last_err = e
            status = e.response.status_code if e.response is not None else 0
            # 401/404/410 是确定性的"没有这个地址"，换身份也没用，直接放弃
            if status in (401, 404, 410):
                break
            continue
        except Exception as e:  # noqa: BLE001
            last_err = e
            continue

        if len(resp.content) > 8 * 1024 * 1024:
            raise ValueError("响应过大（>8MB），跳过")

        # 1) 直接当文本 JSON 解析
        if not _looks_binary(resp):
            text = decode_text(resp)
            try:
                data = parse_json_lenient(text)
                kind = classify(data)
                if kind:
                    return kind, data
            except Exception as e:  # noqa: BLE001
                last_err = e
                head = text[:600].strip()
                if len(head) > 200 and re.fullmatch(r"[0-9a-fA-F\s]+", head):
                    # 整段十六进制 = 加密后的配置，换身份也一样，直接判定不可用
                    raise ValueError("返回十六进制加密数据，不是明文配置") from None
                if head.lower().startswith(("<!doctype", "<html", "<?xml", "<")):
                    last_err = ValueError("返回网页内容，不是配置接口")

        # 2) 图片型配置：base64 附在文件尾部
        carried = extract_carried_json(resp.content)
        if carried:
            return classify(carried), carried  # type: ignore[return-value]

        if _looks_binary(resp):
            last_err = ValueError("返回图片/二进制文件，且未找到内嵌配置")
        elif last_err is None:
            last_err = ValueError("不是 TVBox 配置（缺少 sites/lives/urls 等字段）")

    raise last_err if last_err else ValueError("抓取失败")


def expand_multi(
    data: dict, timeout: int, retries: int, limit: int, delay: float
) -> list[tuple[str, dict]]:
    """把多仓订阅展开一层：抓取每个子仓，返回 [(子仓地址, 配置), ...]。

    兼容三种写法：{"urls":[{"url":…}]}、{"subs"/"repos":[{"url":…}]}、
    以及 {"storeHouse":[{"sourceName":…,"sourceUrl":…}]}。
    """
    subs = (
        data.get("urls")
        or data.get("subs")
        or data.get("repos")
        or data.get("storeHouse")
        or []
    )
    out: list[tuple[str, dict]] = []
    count = 0
    for entry in subs:
        if count >= limit:
            break
        if isinstance(entry, dict):
            sub_url = entry.get("url") or entry.get("sourceUrl")
        else:
            sub_url = entry
        if not isinstance(sub_url, str) or not sub_url.startswith("http"):
            continue
        count += 1
        try:
            # 子仓多是别人家的地址，超时和重试收紧一点，避免拖长整体耗时
            kind, sub = fetch_config(sub_url, max(8, timeout - 5), 1)
            if kind == "single":
                out.append((sub_url, sub))
                log(f"         └ 子仓 OK {sub_url[:70]}")
        except Exception as e:  # noqa: BLE001
            log(f"         └ 子仓 FAIL {sub_url[:70]} -> {e}")
        time.sleep(min(delay, 0.4))
    return out


# --------------------------------------------------------------------------- #
# 3. 合并为单仓
# --------------------------------------------------------------------------- #
def _dedupe(items: list, key_fn) -> list:
    seen = set()
    out = []
    for it in items:
        k = key_fn(it)
        if k in seen:
            continue
        seen.add(k)
        out.append(it)
    return out


def resolve_rel(url: str, origin: str) -> str:
    """把站点里的相对 jar 解析成绝对地址（相对原配置所在目录）。"""
    if not isinstance(url, str) or not url:
        return url
    if url.startswith(("http://", "https://", "data:")):
        return url
    if not origin.startswith(("http://", "https://")):
        return url
    try:
        return urllib.parse.urljoin(origin, url)
    except Exception:
        return url


def merge_single(entries: list[tuple[str, str, dict]], max_sites: int) -> dict | None:
    """把多个单仓配置合并成一份聚合单仓。

    entries: [(源名称, 源地址, 配置), ...]，源地址用于解析相对 jar。
    - 顶层字段（spider/logo/wallpaper…）取基底配置，warningText 换成聚合说明
    - sites 按 (key, api) 去重，key 冲突时追加源前缀，保证 key 唯一；没有 api 的无效站点丢弃
    - lives / parses / doh / rules / flags 合并去重
    """
    entries = [(n, o, c) for n, o, c in entries if isinstance(c, dict)]
    if not entries:
        return None
    configs = [c for _n, _o, c in entries]

    # 基底优先选 spider 为绝对地址的配置：相对路径（./xxx.jar）在别人仓库外会失效
    base = next(
        (
            c
            for c in configs
            if isinstance(c.get("spider"), str)
            and c["spider"].startswith(("http://", "https://"))
        ),
        configs[0],
    )
    skip = set(MERGE_LIST_FIELDS) | {"sites", "warningText", "ads"}
    merged: dict = {k: v for k, v in base.items() if k not in skip}

    site_keys: set[str] = set()
    site_pairs: set[tuple] = set()
    sites: list[dict] = []
    dropped = 0
    for idx, (name, origin, cfg) in enumerate(entries):
        tag = slugify(name)
        if not re.search(r"[a-z]", tag):
            tag = f"s{idx + 1}"  # 纯中文名没有可用 ascii 片段，用序号兜底
        for site in cfg.get("sites") or []:
            if not isinstance(site, dict):
                continue
            api = site.get("api") or ""
            base_key = str(site.get("key") or site.get("name") or "")
            if not base_key:
                dropped += 1
                continue
            # type 3（csp_xxx）必须有 api 才能落到具体的 spider 类上
            if not api and site.get("type") != 0:
                dropped += 1
                continue
            pair = (base_key, api)
            if pair in site_pairs:
                continue
            site_pairs.add(pair)

            site = dict(site)
            if site.get("jar"):
                site["jar"] = resolve_rel(site["jar"], origin)

            key = base_key
            if key in site_keys:
                key = f"{tag}_{base_key}"
                n = 2
                while key in site_keys:
                    key = f"{tag}_{base_key}_{n}"
                    n += 1
                site["key"] = key
            site_keys.add(key)
            sites.append(site)

    if dropped:
        log(f"      丢弃 {dropped} 个缺字段/无 api 的无效站点")

    merged["sites"] = sites[:max_sites] if max_sites and len(sites) > max_sites else sites

    for field in MERGE_LIST_FIELDS:
        pool: list = []
        for cfg in configs:
            v = cfg.get(field)
            if isinstance(v, list):
                pool.extend(v)
        if not pool:
            continue
        if field == "flags":
            merged[field] = _dedupe([str(x) for x in pool], lambda x: x)
        else:
            merged[field] = _dedupe(
                [x for x in pool if isinstance(x, dict)],
                lambda x: (x.get("name") or "", x.get("url") or "", x.get("type") or ""),
            )

    merged["warningText"] = (
        f"本配置由 {len(configs)} 个公开接口自动聚合生成（共 {len(merged['sites'])} 个站点），"
        "仅供学习交流，请勿商用。数据来源：萤河指南影视仓接口页"
    )
    return merged


# --------------------------------------------------------------------------- #
# 4. 输出
# --------------------------------------------------------------------------- #
def write_json(path: str, data) -> None:
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, "w", encoding="utf-8") as f:
        json.dump(data, f, ensure_ascii=False, indent=2)
        f.write("\n")


def write_badge(ok: int, total: int) -> None:
    if total == 0 or ok == 0:
        color = "red"
    elif ok < total:
        color = "orange"
    else:
        color = "green"
    write_json(
        os.path.join(OUTPUT_DIR, "shield.json"),
        {
            "schemaVersion": 1,
            "label": "TVBox 接口",
            "message": f"{ok}/{total} 可用",
            "color": color,
        },
    )


def update_readme(status: dict) -> None:
    if not os.path.exists(README_PATH):
        return
    with open(README_PATH, "r", encoding="utf-8") as f:
        readme = f.read()
    if STATUS_START not in readme or STATUS_END not in readme:
        return

    ok = status["ok"]
    total = status["attempted"]
    lines = [
        f"> 🔄 最近更新：{status['updated_at']}（北京时间） · 可用 **{ok}/{total}** · "
        f"聚合站点 **{status['total_sites']}** 个",
        "",
        "| 接口名称 | 类型 | 状态 | 地址 |",
        "| --- | --- | --- | --- |",
    ]
    for s in status["sources"]:
        if s.get("excluded") == "skip":
            flag = "🚫 已排除"
        elif s.get("excluded") == "no_merge":
            flag = "➖ 不合并"
        elif s.get("hidden"):
            flag = "🙈 隐藏"
        elif s.get("cached"):
            flag = "📦 缓存"
        elif s.get("ok"):
            flag = "✅ 可用"
        else:
            flag = "❌ 失效"
        kind = {"single": "单仓", "multi": "多仓", "multi-expanded": "多仓→单仓"}.get(
            s.get("kind") or "", "-"
        )
        url = s["url"].replace("|", "/")
        if len(url) > 60:
            url = url[:57] + "..."
        lines.append(f"| {s['name']} | {kind} | {flag} | `{url}` |")

    block = "\n".join(lines)
    prefix = readme.split(STATUS_START, 1)[0]
    suffix = readme.split(STATUS_END, 1)[1]
    with open(README_PATH, "w", encoding="utf-8") as f:
        f.write(f"{prefix}{STATUS_START}\n{block}\n{STATUS_END}{suffix}")


# --------------------------------------------------------------------------- #
# 4. 排除规则
# --------------------------------------------------------------------------- #
def _as_list(*vals) -> list[str]:
    """把 "a,b" / ["a","b"] / None 统一成去空白的字符串列表。"""
    out: list[str] = []
    for v in vals:
        if isinstance(v, str):
            out += [x.strip() for x in v.replace("，", ",").split(",") if x.strip()]
        elif isinstance(v, (list, tuple)):
            out += [str(x).strip() for x in v if str(x).strip()]
    return out


def load_exclude(cfg: dict, args=None) -> dict:
    """读取排除清单。优先级：命令行参数 > 环境变量 > config/config.json。"""
    ex = cfg.get("exclude") or {}
    if isinstance(ex, list):  # 允许简写成 ["源A","源B"]
        ex = {"names": ex}

    mode = (getattr(args, "exclude_mode", None) or os.environ.get("EXCLUDE_MODE")
            or ex.get("mode") or "skip").strip().lower()
    if mode not in ("skip", "no_merge"):
        log(f"!! 未知的 exclude 模式 {mode}，回退为 skip")
        mode = "skip"

    return {
        "mode": mode,
        "names": _as_list(ex.get("names"), os.environ.get("EXCLUDE_NAMES"),
                          getattr(args, "exclude", None)),
        "urls": _as_list(ex.get("urls"), os.environ.get("EXCLUDE_URLS"),
                         getattr(args, "exclude_url", None)),
        "keywords": _as_list(ex.get("keywords"), os.environ.get("EXCLUDE_KEYWORDS"),
                             getattr(args, "exclude_keyword", None)),
    }


def exclude_reason(item: dict, ex: dict) -> str | None:
    """判断一个接口是否命中排除清单，命中返回可读原因。

    names 走精确匹配（"摸鱼儿" 不会误伤 "摸鱼儿-备选"），
    想模糊命中就用 keywords，urls 走子串匹配（填域名片段即可）。
    """
    name = (item.get("name") or "").strip()
    url = (item.get("url") or "").strip()
    desc = (item.get("desc") or "").strip()
    flat = name.replace(" ", "")
    for n in ex["names"]:
        if flat == n.replace(" ", ""):
            return f"名称={n}"
    for u in ex["urls"]:
        if u.lower() in url.lower():
            return f"地址含 {u}"
    for k in ex["keywords"]:
        kl = k.lower()
        if kl in name.lower() or kl in url.lower() or kl in desc.lower():
            return f"关键词={k}"
    return None


# --------------------------------------------------------------------------- #
# 主流程
# --------------------------------------------------------------------------- #
def parse_args(argv=None):
    import argparse

    p = argparse.ArgumentParser(description="影视仓接口抓取与聚合")
    p.add_argument("--page-url", help="覆盖抓取页面")
    p.add_argument("--exclude", action="append", metavar="名称",
                   help="按接口名称排除，可用逗号分隔或重复多次")
    p.add_argument("--exclude-url", action="append", metavar="片段",
                   help="按地址片段排除，如 kstore.vip")
    p.add_argument("--exclude-keyword", action="append", metavar="关键词",
                   help="按名称/地址里的关键词模糊排除")
    p.add_argument("--exclude-mode", choices=["skip", "no_merge"],
                   help="skip=完全不抓不合并（默认），no_merge=抓取但只进多仓订阅")
    return p.parse_args(argv)


def main(argv=None) -> int:
    args = parse_args(argv)
    cfg = {}
    if os.path.exists(CONFIG_FILE):
        with open(CONFIG_FILE, "r", encoding="utf-8") as f:
            cfg = json.load(f)

    page_url = getattr(args, "page_url", None) or os.environ.get("PAGE_URL") or cfg.get("page_url") or DEFAULT_PAGE
    include_hidden = os.environ.get("INCLUDE_HIDDEN", "").lower() in ("1", "true", "yes") or bool(
        cfg.get("include_hidden")
    )
    expand = bool(cfg.get("expand_multi", True))
    max_sub = int(cfg.get("max_sub_repos", 12))
    max_sites = int(cfg.get("max_sites", 800))
    timeout = int(cfg.get("timeout", 15))
    retries = int(cfg.get("retries", 2))
    delay = float(cfg.get("delay", 1.0))
    max_run_seconds = int(os.environ.get("MAX_RUN_SECONDS") or cfg.get("max_run_seconds", 780))
    deadline = time.time() + max_run_seconds

    repo = os.environ.get("GITHUB_REPOSITORY") or os.environ.get("REPO") or DEFAULT_REPO
    raw_base = (os.environ.get("RAW_BASE") or f"https://raw.githubusercontent.com/{repo}/main").rstrip("/")

    os.makedirs(OUTPUT_DIR, exist_ok=True)
    os.makedirs(SOURCES_DIR, exist_ok=True)

    # ---------- 抓页面 ----------
    log(f"[1/3] 抓取页面：{page_url}")
    resp = http_get(page_url, timeout=timeout, retries=retries)
    scraped = scrape_sources(decode_text(resp))
    log(f"      解析到 {len(scraped)} 个接口条目（隐藏 {sum(1 for s in scraped if s['hidden'])} 个）")
    if not scraped:
        log("!! 页面结构可能变了，一条都没解析到，中止")
        return 1

    ex = load_exclude(cfg, args)
    if ex["names"] or ex["urls"] or ex["keywords"]:
        log(f"      排除清单（mode={ex['mode']}）：名称={ex['names'] or '-'} "
            f"地址={ex['urls'] or '-'} 关键词={ex['keywords'] or '-'}")

    targets: list[dict] = []
    for s in scraped:
        if s["hidden"] and not include_hidden:
            continue
        reason = exclude_reason(s, ex)
        if reason:
            s = dict(s)
            s["exclude_reason"] = reason
        targets.append(s)
    log(f"      本次参与抓取 {len(targets)} 个"
        f"（其中排除 {sum(1 for s in targets if s.get('exclude_reason'))} 个）")

    # ---------- 逐个抓取 ----------
    log("[2/3] 抓取并校验各接口配置")
    status_sources: list[dict] = []
    singles: list[tuple[str, str, dict]] = []  # (源名称, 源地址, 配置)
    subs: list[dict] = []
    ok = 0

    for s in targets:
        sid = make_source_id(s["name"], s["url"])
        entry = {
            "id": sid,
            "name": s["name"],
            "desc": s["desc"],
            "thanks": s["thanks"],
            "url": s["url"],
            "hidden": s["hidden"],
            "kind": None,
            "ok": False,
            "cached": False,
            "sites": 0,
            "error": None,
            "excluded": None,
        }
        cache_path = os.path.join(SOURCES_DIR, f"{sid}.json")

        # skip 模式：当作页面上没有这一条，连缓存一起清掉
        if s.get("exclude_reason") and ex["mode"] == "skip":
            entry["excluded"] = "skip"
            entry["error"] = f"按配置排除（{s['exclude_reason']}）"
            if os.path.exists(cache_path):
                os.remove(cache_path)
            status_sources.append(entry)
            log(f"      [EXCL] {s['name']}  {s['exclude_reason']}")
            continue
        if s.get("exclude_reason"):
            # no_merge 模式：照常抓，只是不进聚合单仓
            entry["excluded"] = "no_merge"

        if time.time() > deadline:
            # 超出时间预算，剩余条目不再抓取，避免 Actions 超时被强杀
            entry["error"] = "超出单次运行时间预算，跳过"
            status_sources.append(entry)
            log(f"      [SKIP] {s['name']}  超出时间预算")
            continue

        try:
            kind, data = fetch_config(s["url"], timeout, retries)
            entry["kind"] = kind
            payload = data
            got: list[tuple[str, dict]] = []
            if kind == "single":
                got = [(s["url"], data)]
                entry["sites"] = len(data.get("sites") or [])
            elif expand:
                got = expand_multi(data, timeout, retries, max_sub, delay)
                entry["kind"] = "multi-expanded"
                entry["sites"] = sum(len(g.get("sites") or []) for _u, g in got)
                if not got:
                    raise ValueError("多仓展开后没有可用子仓")
            if not got and kind != "multi":
                raise ValueError("配置里没有 sites")

            if not s.get("exclude_reason"):
                for origin, g in got:
                    singles.append((s["name"], origin, g))
            write_json(cache_path, payload)
            subs.append({"name": s["name"], "url": f"{raw_base}/output/sources/{sid}.json"})
            entry["ok"] = True
            ok += 1
            tail = "，不参与合并" if s.get("exclude_reason") else ""
            log(f"      [OK]   {s['name']}  ({entry['kind']}, {entry['sites']} 站{tail})")
        except Exception as e:  # noqa: BLE001
            entry["error"] = str(e)[:200]
            # 全部失败时退回上次成功的缓存，避免聚合文件突然缩水
            if os.path.exists(cache_path):
                try:
                    with open(cache_path, "r", encoding="utf-8") as f:
                        cached = json.load(f)
                    kind = classify(cached)
                    if kind == "single":
                        if not s.get("exclude_reason"):
                            singles.append((s["name"], s["url"], cached))
                        subs.append(
                            {"name": s["name"], "url": f"{raw_base}/output/sources/{sid}.json"}
                        )
                        entry.update(
                            ok=True, cached=True, kind="single",
                            sites=len(cached.get("sites") or []),
                        )
                        ok += 1
                        log(f"      [CACH] {s['name']}  -> {entry['error']}")
                except Exception:
                    pass
            if not entry["ok"]:
                log(f"      [FAIL] {s['name']}  -> {entry['error']}")
        status_sources.append(entry)
        time.sleep(delay)

    # ---------- 聚合输出 ----------
    log("[3/3] 生成聚合配置")
    merged = merge_single(singles, max_sites)
    if merged is None:
        log("!! 没有任何可用配置，保留上一版 output/tvbox.json 不变")
        return 1

    write_json(os.path.join(OUTPUT_DIR, "tvbox.json"), merged)
    write_json(os.path.join(OUTPUT_DIR, "subscription.json"), {"urls": subs})

    tz = datetime.timezone(datetime.timedelta(hours=8))
    now = datetime.datetime.now(tz).strftime("%Y-%m-%d %H:%M:%S")
    excluded_skipped = sum(1 for s in status_sources if s.get("excluded") == "skip")
    excluded_nomerge = sum(1 for s in status_sources if s.get("excluded") == "no_merge")
    status = {
        "updated_at": now,
        "page_url": page_url,
        "repo": repo,
        "scraped": len(scraped),
        "attempted": len(targets),
        "ok": ok,
        "sources_merged": len(singles),
        "total_sites": len(merged["sites"]),
        "exclude": {
            "mode": ex["mode"],
            "names": ex["names"],
            "urls": ex["urls"],
            "keywords": ex["keywords"],
            "skipped": excluded_skipped,
            "no_merge": excluded_nomerge,
        },
        "sources": status_sources,
    }
    write_json(os.path.join(OUTPUT_DIR, "sources.json"), status_sources)
    write_json(os.path.join(OUTPUT_DIR, "status.json"), status)
    write_badge(ok, len(targets))
    update_readme(status)

    log("=" * 56)
    log(f"可用接口：{ok}/{len(targets)}")
    if excluded_skipped or excluded_nomerge:
        log(f"排除生效：跳过 {excluded_skipped} 个，抓取但不合并 {excluded_nomerge} 个")
    log(f"聚合单仓：output/tvbox.json（{len(merged['sites'])} 个站点）")
    log(f"多仓订阅：output/subscription.json（{len(subs)} 条）")
    log("=" * 56)
    return 0 if ok > 0 else 1


if __name__ == "__main__":
    sys.exit(main())
