#!/usr/bin/env python3.12
"""Differential test of libraries/url (no Rust build is run here).

Three references are used:

  * a model of the strict profile written here with regular expressions, plus the WHATWG
    IPv6 parser and serializer transliterated from url 2.5.9 (`host.rs`), the encode sets
    of `parser.rs` and `form_urlencoded` 1.2.3, and the url 2.5.9 mutators
    (`PathSegmentsMut::pop_if_empty` and `extend`, `query_pairs_mut().append_pair`,
    `set_query`, `set_path`); every line of output is compared with it;
  * Python's `urllib.parse.urlsplit` and `ipaddress.IPv6Address` on every accepted URL:
    scheme, host (as an address for IPv4 and IPv6), port, path, query and fragment must
    agree with what the library returns, up to the documented normalizations;
  * Python's `urllib.parse.quote_plus` (form serializer) and `parse_qsl` (form parser,
    ASCII bodies) and `bytes.decode("utf-8", "replace")` (lossy UTF-8).

Usage (from libraries/url):
  $K --package conformance build
  python3.12 -I conformance/compare.py [--quick] [--seed N] [--show N]
"""

import argparse
import ipaddress
import os
import random
import re
import subprocess
import sys
import urllib.parse

HERE = os.path.dirname(os.path.abspath(__file__))
BINARY = os.path.join(HERE, "target", "debug", "url_vectors")

MAX_INPUT = 4096
CAP = 16384

E_CHARACTER, E_SCHEME, E_CREDENTIALS, E_HOST, E_IPV4, E_IPV6, E_PORT, E_PATH, E_QUERY, \
    E_FRAGMENT, E_TOOLONG, E_BUFFER, E_SEGMENT = range(1, 14)

# ---------------------------------------------------------------------------------------
# Character classes and encode sets (url 2.5.9 parser.rs, form_urlencoded 1.2.3)
# ---------------------------------------------------------------------------------------

URL_CP = set(b"abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789!$&'()*+,-./:;=?@_~")
CONTROLS = set(range(0, 32)) | {127}
QUERY_SET = CONTROLS | set(b' "#<>')
SPECIAL_QUERY_SET = QUERY_SET | {ord("'")}
PATH_SET = QUERY_SET | set(b"?^`{}")
PATH_SEGMENT_SET = PATH_SET | set(b"/%")
SPECIAL_PATH_SEGMENT_SET = PATH_SEGMENT_SET | {ord("\\")}
FORM_PLAIN = set(b"*-._0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz")


def pct_encode(data, enc_set):
    out = bytearray()
    for b in data:
        if b >= 128 or b in enc_set:
            out += b"%%%02X" % b
        else:
            out.append(b)
    return bytes(out)


def form_serialize(data):
    out = bytearray()
    for b in data:
        if b in FORM_PLAIN:
            out.append(b)
        elif b == 32:
            out += b"+"
        else:
            out += b"%%%02X" % b
    return bytes(out)


# ---------------------------------------------------------------------------------------
# WHATWG IPv6 (transliteration of url 2.5.9 host.rs parse_ipv6addr / write_ipv6)
# ---------------------------------------------------------------------------------------

def parse_ipv6(inp):
    n = len(inp)
    pieces = [0] * 8
    pp = 0
    compress = None
    i = 0
    is_v4 = False
    if n < 2:
        return None
    if inp[0] == 58:
        if inp[1] != 58:
            return None
        i = 2
        pp = 1
        compress = 1
    while i < n:
        if pp == 8:
            return None
        if inp[i] == 58:
            if compress is not None:
                return None
            i += 1
            pp += 1
            compress = pp
            continue
        start = i
        end = min(n, start + 4)
        value = 0
        while i < end:
            c = chr(inp[i])
            if c in "0123456789abcdefABCDEF":
                value = value * 16 + int(c, 16)
                i += 1
            else:
                break
        if i < n:
            if inp[i] == 46:
                if i == start:
                    return None
                i = start
                if pp > 6:
                    return None
                is_v4 = True
            elif inp[i] == 58:
                i += 1
                if i == n:
                    return None
            else:
                return None
        if is_v4:
            break
        pieces[pp] = value
        pp += 1
    if is_v4:
        if pp > 6:
            return None
        seen = 0
        while i < n:
            if seen > 0:
                if seen < 4 and inp[i] == 46:
                    i += 1
                else:
                    return None
            piece = None
            while i < n and 48 <= inp[i] <= 57:
                d = inp[i] - 48
                if piece is None:
                    piece = d
                elif piece == 0:
                    return None
                else:
                    piece = piece * 10 + d
                    if piece > 255:
                        return None
                i += 1
            if piece is None:
                return None
            pieces[pp] = pieces[pp] * 256 + piece
            seen += 1
            if seen in (2, 4):
                pp += 1
        if seen != 4:
            return None
    if i < n:
        return None
    if compress is not None:
        swaps = pp - compress
        pp = 7
        while pp != 0 and swaps > 0:
            pieces[pp], pieces[compress + swaps - 1] = pieces[compress + swaps - 1], pieces[pp]
            swaps -= 1
            pp -= 1
    elif pp != 8:
        return None
    v = 0
    for p in pieces:
        v = (v << 16) | p
    return v


def write_ipv6(v):
    segs = [(v >> (16 * (7 - k))) & 0xFFFF for k in range(8)]
    longest, longest_len, start = -1, -1, -1
    for k in range(8):
        if segs[k] == 0:
            if start < 0:
                start = k
        else:
            if start >= 0 and k - start > longest_len:
                longest, longest_len = start, k - start
            start = -1
    if start >= 0 and 8 - start > longest_len:
        longest, longest_len = start, 8 - start
    if longest_len < 2:
        cs, ce = -1, -2
    else:
        cs, ce = longest, longest + longest_len
    out = ""
    i = 0
    while i < 8:
        if i == cs:
            out += ":"
            if i == 0:
                out += ":"
            if ce < 8:
                i = ce
            else:
                break
        out += "%x" % segs[i]
        if i < 7:
            out += ":"
        i += 1
    return out


# ---------------------------------------------------------------------------------------
# The strict profile
# ---------------------------------------------------------------------------------------

SCHEME_RE = re.compile(rb"(?i:(https?))://")
LABEL_RE = re.compile(rb"[A-Za-z0-9_-]{1,63}")
NUM_LABEL_RE = re.compile(rb"[0-9]+|0[xX][0-9A-Fa-f]*")
OCTET_RE = re.compile(rb"0|[1-9][0-9]{0,2}")
PORT_RE = re.compile(rb"0|[1-9][0-9]{0,4}")
ESC = rb"%[0-9A-Fa-f]{2}"
CP_NOQ = rb"[A-Za-z0-9!$&'()*+,\-./:;=@_~]"
CP = rb"[A-Za-z0-9!$&'()*+,\-./:;=?@_~]"
PATH_RE = re.compile(rb"/(?:" + CP_NOQ + rb"|" + ESC + rb")*")
COMPONENT_RE = re.compile(rb"(?:" + CP + rb"|" + ESC + rb")*")
DOT_SEGMENTS = {b".", b"..", b"%2e", b".%2e", b"%2e.", b"%2e%2e"}


def is_dot(seg):
    return seg.lower() in DOT_SEGMENTS


def domain_ok(h):
    if len(h) == 0 or len(h) > 253:
        return False
    labels = h.split(b".")
    for lab in labels:
        if not LABEL_RE.fullmatch(lab):
            return False
        if lab[:4].lower() == b"xn--":
            return False
    return True


def ipv4_canonical(h):
    parts = h.split(b".")
    if len(parts) != 4:
        return None
    v = 0
    for p in parts:
        if not OCTET_RE.fullmatch(p) or int(p) > 255:
            return None
        v = v * 256 + int(p)
    return v


def path_ok(p, no_q=True):
    if not PATH_RE.fullmatch(p):
        return False
    return not any(is_dot(s) for s in p[1:].split(b"/"))


def ref_parse(inp):
    """('E', code) or a dict describing the accepted URL."""
    if len(inp) > MAX_INPUT:
        return ("E", E_TOOLONG)
    if any(b < 33 or b > 126 or b == 92 for b in inp):
        return ("E", E_CHARACTER)
    m = SCHEME_RE.match(inp)
    if not m or len(inp) < 8:
        return ("E", E_SCHEME)
    scheme = m.group(1).lower()
    rest = inp[m.end():]
    am = re.match(rb"[^/?#]*", rest)
    auth = am.group(0)
    after = rest[am.end():]
    if b"@" in auth:
        return ("E", E_CREDENTIALS)
    v4 = hi = lo = 0
    if auth.startswith(b"["):
        c = auth.find(b"]")
        if c < 0:
            return ("E", E_IPV6)
        v = parse_ipv6(auth[1:c])
        if v is None:
            return ("E", E_IPV6)
        port_part = auth[c + 1:]
        if port_part and not port_part.startswith(b":"):
            return ("E", E_IPV6)
        kind = 3
        host = b"[" + write_ipv6(v).encode() + b"]"
        hi, lo = v >> 64, v & (2 ** 64 - 1)
    else:
        c = auth.find(b":")
        h = auth if c < 0 else auth[:c]
        port_part = b"" if c < 0 else auth[c:]
        if not domain_ok(h):
            return ("E", E_HOST)
        last = h.split(b".")[-1]
        if NUM_LABEL_RE.fullmatch(last):
            v = ipv4_canonical(h)
            if v is None:
                return ("E", E_IPV4)
            kind = 2
            v4 = v
            host = h
        else:
            kind = 1
            host = h.lower()
    port = 0
    has_port = False
    if port_part:
        t = port_part[1:]
        if not PORT_RE.fullmatch(t) or int(t) > 65535:
            return ("E", E_PORT)
        pv = int(t)
        if pv != {b"http": 80, b"https": 443}[scheme]:
            has_port, port = True, pv
    pm = re.match(rb"[^?#]*", after)
    path = pm.group(0)
    after = after[pm.end():]
    if path and not path_ok(path):
        return ("E", E_PATH)
    query = None
    if after.startswith(b"?"):
        qm = re.match(rb"[^#]*", after[1:])
        query = qm.group(0)
        after = after[1 + qm.end():]
        if not COMPONENT_RE.fullmatch(query):
            return ("E", E_QUERY)
    fragment = None
    if after.startswith(b"#"):
        fragment = after[1:]
        if not COMPONENT_RE.fullmatch(fragment):
            return ("E", E_FRAGMENT)
    origin = scheme + b"://" + host + (b":%d" % port if has_port else b"")
    return {
        "scheme": scheme, "kind": kind, "host": host, "port": port, "has_port": has_port,
        "origin": origin, "path": path or b"/",
        "query": None if query is None else query.replace(b"'", b"%27"),
        "fragment": fragment, "v4": v4, "hi": hi, "lo": lo,
    }


def serialization(u):
    s = u["origin"] + u["path"]
    if u["query"] is not None:
        s += b"?" + u["query"]
    if u["fragment"] is not None:
        s += b"#" + u["fragment"]
    return s


def u_fields(u):
    """(path_start, path_end, has_query, query_end, has_fragment, len, serialization)."""
    ps = len(u["origin"])
    pe = ps + len(u["path"])
    qe = pe + (0 if u["query"] is None else 1 + len(u["query"]))
    s = serialization(u)
    return ps, pe, u["query"] is not None, qe, u["fragment"] is not None, len(s), s


def b(x):
    return "1" if x else "0"


def url_line(r, cap=CAP):
    if isinstance(r, tuple):
        return "U 0 %d" % r[1]
    ps, pe, hq, qe, hf, n, s = u_fields(r)
    if n > cap:
        return "U 0 %d" % E_BUFFER
    scheme = 1 if r["scheme"] == b"http" else 2
    hs = len(r["scheme"]) + 3
    he = hs + len(r["host"])
    pod = r["port"] if r["has_port"] else (80 if scheme == 1 else 443)
    loop = (r["kind"] == 2 and r["v4"] >> 24 == 127) or (r["kind"] == 3 and r["hi"] == 0 and r["lo"] == 1)
    return "U 1 %d %d %d %d %d %s %d %d %s %d %s %d %d %d %d %d %s %s" % (
        scheme, r["kind"], hs, he, r["port"], b(r["has_port"]), ps, pe, b(hq), qe, b(hf), n,
        r["v4"], r["hi"], r["lo"], pod, b(loop), s.decode())


# ---------------------------------------------------------------------------------------
# Cross-check of accepted URLs with urllib.parse and ipaddress
# ---------------------------------------------------------------------------------------

def eight_groups(inp):
    """`::` next to eight explicit groups: WHATWG reads it as no group, Python refuses."""
    inner = inp[inp.index(b"[") + 1:inp.index(b"]")]
    return b"::" in inner and inner.replace(b"::", b":").strip(b":").count(b":") == 7


def cross_check(inp, r):
    """A list of disagreements with Python (empty when they agree)."""
    bad = []
    text = inp.decode("ascii")
    try:
        sp = urllib.parse.urlsplit(text)
    except ValueError:
        if r["kind"] == 3 and eight_groups(inp):
            return []
        return ["urlsplit refused"]
    if sp.scheme.encode() != r["scheme"]:
        bad.append("scheme")
    if "@" in sp.netloc:
        bad.append("userinfo")
    host = sp.hostname
    if r["kind"] == 3:
        try:
            if int(ipaddress.IPv6Address(host)) != (r["hi"] << 64 | r["lo"]):
                bad.append("ipv6 value")
        except ValueError:
            # Python refuses `::` standing for no group (eight groups plus `::`), which
            # the WHATWG parser accepts.
            if not eight_groups(inp):
                bad.append("ipv6 refused by python")
    elif r["kind"] == 2:
        if int(ipaddress.IPv4Address(host)) != r["v4"]:
            bad.append("ipv4 value")
    elif host is None or host.encode() != r["host"]:
        bad.append("host")
    try:
        port = sp.port
    except ValueError:
        port = "error"
    want_port = r["port"] if r["has_port"] else None
    if port != want_port and not (port in (80, 443) and not r["has_port"]
                                  and port == {b"http": 80, b"https": 443}[r["scheme"]]):
        bad.append("port")
    if (sp.path or "/").encode() != r["path"]:
        bad.append("path")
    want_q = b"" if r["query"] is None else r["query"]
    if sp.query.encode().replace(b"'", b"%27") != want_q:
        bad.append("query")
    if sp.fragment.encode() != (r["fragment"] or b""):
        bad.append("fragment")
    return bad


# ---------------------------------------------------------------------------------------
# Mutators (url 2.5.9 semantics; refusals of the strict profile noted)
# ---------------------------------------------------------------------------------------

def apply_op(u, op, a, bb, cap):
    """(new url or None, error code)."""
    u = dict(u)
    if op == 1:
        if u["path"] != b"/" and u["path"].endswith(b"/"):
            u["path"] = u["path"][:-1]
        return u, 0
    if op == 2:
        if any(c in (9, 10, 13) for c in a):
            return None, E_SEGMENT
        if a in (b".", b".."):
            return u, 0
        p = u["path"]
        if len(p) > 1:
            p += b"/"
        u["path"] = p + pct_encode(a, SPECIAL_PATH_SEGMENT_SET)
    elif op == 3:
        q = u["query"]
        pair = form_serialize(a) + b"=" + form_serialize(bb)
        if q is None:
            u["query"] = pair
        elif q == b"":
            u["query"] = pair
        else:
            u["query"] = q + b"&" + pair
    elif op == 4:
        stripped = bytes(c for c in a if c not in (9, 10, 13))
        u["query"] = pct_encode(stripped, SPECIAL_QUERY_SET)
    elif op == 5:
        u["query"] = None
    elif op == 6:
        if not (a and path_ok(a)):
            return None, E_PATH
        u["path"] = a
    if len(serialization(u)) > cap:
        return None, E_BUFFER
    return u, 0


def mutate_line(url_in, cap, ops):
    r = ref_parse(url_in)
    line = url_line(r, cap)
    if isinstance(r, tuple) or len(serialization(r)) > cap:
        cur = None
    else:
        cur = r
    for op, a, bb in ops:
        if cur is None:
            line += " !"
            return line
        nxt, err = apply_op(cur, op, a, bb, cap)
        if nxt is None:
            line += " 0 %d 0 0 0 0 0 0 - 1" % err
            continue
        ps, pe, hq, qe, hf, n, s = u_fields(nxt)
        line += " 1 0 %d %d %s %d %s %d %s 1" % (ps, pe, b(hq), qe, b(hf), n, s.decode())
        cur = nxt
    return line


# ---------------------------------------------------------------------------------------
# Forms
# ---------------------------------------------------------------------------------------

def pct_decode_bytes(t):
    out = bytearray()
    i = 0
    while i < len(t):
        c = t[i]
        if c == 43:
            out.append(32)
            i += 1
        elif c == 37 and i + 2 < len(t) and re.fullmatch(rb"[0-9A-Fa-f]{2}", t[i + 1:i + 3]):
            out.append(int(t[i + 1:i + 3], 16))
            i += 3
        else:
            out.append(c)
            i += 1
    return bytes(out)


def form_pairs(body):
    """The spans and decoded parts of form_urlencoded::parse."""
    res = []
    pos = 0
    for seq in body.split(b"&"):
        start = pos
        pos += len(seq) + 1
        if not seq:
            continue
        eq = seq.find(b"=")
        if eq < 0:
            ns, ne, vs, ve = start, start + len(seq), start + len(seq), start + len(seq)
        else:
            ns, ne, vs, ve = start, start + eq, start + eq + 1, start + len(seq)
        res.append((ns, ne, vs, ve))
    return res


def decoded(t):
    if len(t) > 4096:
        return None
    return pct_decode_bytes(t).decode("utf-8", "replace").encode("utf-8")


def pairs_line(body):
    out = "P"
    for ns, ne, vs, ve in form_pairs(body):
        dn = decoded(body[ns:ne])
        dv = decoded(body[vs:ve])
        out += " %d,%d,%d,%d,%s,%s" % (ns, ne, vs, ve, "!" if dn is None else (dn.hex() or "-"),
                                     "!" if dv is None else (dv.hex() or "-"))
    return out


def pairs_cross_check(body):
    """parse_qsl on ASCII bodies against our decoded pairs."""
    if not body.isascii() or any(ve - ns > 4096 for ns, _, _, ve in form_pairs(body)):
        return True
    py = urllib.parse.parse_qsl(body.decode("ascii"), keep_blank_values=True, errors="replace")
    ours = []
    for ns, ne, vs, ve in form_pairs(body):
        ours.append((decoded(body[ns:ne]).decode("utf-8"), decoded(body[vs:ve]).decode("utf-8")))
    return py == ours


# ---------------------------------------------------------------------------------------
# Corpus
# ---------------------------------------------------------------------------------------

def rand_label(rng, n=None):
    alphabet = "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789-_"
    n = n or rng.randint(1, 12)
    return "".join(rng.choice(alphabet) for _ in range(n))


def rand_ipv6_text(rng):
    groups = [rng.choice([0, 0, 0, 1, rng.randint(0, 0xFFFF)]) for _ in range(8)]
    style = rng.randint(0, 6)
    if style == 0:
        return ":".join("%x" % g for g in groups)
    if style == 1:
        return ":".join("%04X" % g for g in groups)
    if style == 2:
        return str(ipaddress.IPv6Address(bytes(sum(([g >> 8, g & 255] for g in groups), []))))
    if style == 3:
        a = rng.randint(0, 7)
        bnd = rng.randint(a, 8)
        left = ":".join("%x" % g for g in groups[:a])
        right = ":".join("%x" % g for g in groups[bnd:])
        return left + "::" + right
    if style == 4:
        return "::ffff:%d.%d.%d.%d" % tuple(rng.randint(0, 255) for _ in range(4))
    if style == 5:
        return ":".join("%x" % g for g in groups[:6]) + ":%d.%d.%d.%d" % tuple(rng.randint(0, 255) for _ in range(4))
    junk = ":".join("%x" % g for g in groups)
    i = rng.randrange(len(junk) + 1)
    return junk[:i] + rng.choice([":", "::", ".", "g", "%", "1.2.3.4", "00000", ""]) + junk[i:]


def rand_host(rng):
    k = rng.randint(0, 9)
    if k <= 2:
        return ".".join(rand_label(rng) for _ in range(rng.randint(1, 4)))
    if k == 3:
        return "%d.%d.%d.%d" % tuple(rng.randint(0, 255) for _ in range(4))
    if k == 4:
        return rng.choice(["127.0.0.1", "127.1", "0x7f.0.0.1", "010.0.0.1", "2130706433", "1.2.3.256",
                           "1.2.3.4.5", "1.2.3", "a.1", "a.0x10", "a.0x", "a.0xg", "1.2.3.4.", "example.com.",
                           "xn--nxasmq6b.com", "XN--abc", "a..b", ".a", "a.", "-a-", "a_b", "localhost",
                           "LOCALHOST", "Niue.SoraMitsu.IO", "a" * 63, "a" * 64, ".".join(["a" * 63] * 4)[:253],
                           ".".join(["a" * 63] * 4)[:254], "08.0.0.1", "0.0.0.0", "255.255.255.255"])
    if k <= 7:
        return "[" + rand_ipv6_text(rng) + "]"
    if k == 8:
        return ""
    return rand_label(rng) + rng.choice(["%41", "!", "*", "~", "=", "é", "[", "]", " "]) + rand_label(rng)


def rand_component(rng, extra=""):
    alphabet = "abcXYZ019!$&'()*+,-./:;=?@_~" + extra
    out = ""
    for _ in range(rng.randint(0, 10)):
        k = rng.randint(0, 12)
        if k == 0:
            out += "%%%02x" % rng.randint(0, 255)
        elif k == 1:
            out += rng.choice(["%", "%4", "%zz", "%2e", "%2E", ".", "..", "#", "?", "\\", " ", "\t", '"', "<", ">",
                               "`", "^", "{", "}", "|", "[", "]", "é", "\x7f", "\x00"])
        else:
            out += rng.choice(alphabet)
    return out


def rand_path(rng):
    k = rng.randint(0, 6)
    if k == 0:
        return ""
    segs = []
    for _ in range(rng.randint(1, 5)):
        if rng.random() < 0.1:
            segs.append(rng.choice([".", "..", "%2e", "%2E%2e", ".%2E", "%2e.", "...", ".a", "a."]))
        else:
            segs.append(rand_component(rng).replace("?", "").replace("#", "").replace("/", ""))
    return "/" + "/".join(segs) + ("/" if rng.random() < 0.2 else "")


def rand_url(rng):
    scheme = rng.choice(["http", "https", "HTTP", "Https", "hTtPs", "ws", "ftp", "file", "httpx", "htt", "mailto"])
    sep = rng.choice(["://"] * 12 + [":/", ":", ":///", "//", ":\\\\"])
    userinfo = rng.choice([""] * 10 + ["user@", "user:pw@", "@", ":@"])
    host = rand_host(rng)
    port = rng.choice([""] * 6 + [":", ":0", ":80", ":443", ":8080", ":65535", ":65536", ":080", ":00", ":1a",
                                  ":99999", ":%d" % rng.randint(0, 70000)])
    path = rand_path(rng)
    query = "" if rng.random() < 0.5 else "?" + rand_component(rng)
    frag = "" if rng.random() < 0.7 else "#" + rand_component(rng)
    return (scheme + sep + userinfo + host + port + path + query + frag).encode("utf-8")


def rand_url_clean(rng):
    """Mostly accepted URLs, so that the accepted set is large."""
    scheme = rng.choice(["http", "https", "HTTP", "Https"])
    k = rng.randint(0, 5)
    if k <= 2:
        host = ".".join(rand_label(rng) for _ in range(rng.randint(1, 4)))
        if rng.random() < 0.3:
            host += "." + rng.choice(["com", "io", "COM", "nu", "localhost"])
    elif k == 3:
        host = "%d.%d.%d.%d" % tuple(rng.choice([0, 1, 10, 127, 192, 255, rng.randint(0, 255)]) for _ in range(4))
    else:
        host = "[" + rand_ipv6_text(rng) + "]"
    port = rng.choice(["", "", ":80", ":443", ":%d" % rng.randint(0, 65535), ":8080"])
    def comp(no_q):
        out = ""
        for _ in range(rng.randint(0, 12)):
            r = rng.random()
            if r < 0.1:
                out += "%%%02X" % rng.randint(0, 255)
            elif r < 0.15:
                out += "'"
            else:
                out += rng.choice("abcxyzABC0189!$&()*+,-.:;=@_~" + ("" if no_q else "?/"))
        return out
    path = "" if rng.random() < 0.2 else "/" + "/".join(comp(True).replace(".", "a") for _ in range(rng.randint(1, 4)))
    query = "" if rng.random() < 0.4 else "?" + comp(False)
    frag = "" if rng.random() < 0.7 else "#" + comp(False)
    return (scheme + "://" + host + port + path + query + frag).encode()


SERVICE_URLS = [
    b"https://niue.soramitsu.io", b"https://niue.soramitsu.io/", b"https://api.niue.example:8443/v1/x?y=z#f",
    b"http://127.0.0.1:8080", b"http://127.0.0.1:8080/", b"http://[::1]:8080/", b"http://localhost:3000",
    b"https://appleid.apple.com/auth/authorize?response_type=code", b"http://LOCALHOST:80/", b"https://a.b:443",
    b"http://[0:0:0:0:0:0:0:1]/", b"http://[::ffff:127.0.0.1]/", b"http://[1:2:3:4::5:6:7:8]/",
    b"http://[1:2:3:4:5:6:7::]/", b"http://[::]/", b"http://[FE80::1]/", b"http://[::1]x/", b"http://[::1]:/",
    b"https://user:pass@example.com/", b"https://example.com/a/../b", b"https://example.com/a/%2e/b",
    b"https://example.com/?q='x'", b"https://example.com/#a#b", b"https://example.com/p?a=1&b=2#frag",
    b"https://torii.example/v1/transaction?x=%41", b"http://example.com:0/", b"wss://example.com/",
    b"https://ex ample.com/", b"https://example.com\\a", b"https://ex%41mple.com/", b"http://", b"http://a",
]


def corpus(rng, quick):
    recs = []
    for u in SERVICE_URLS:
        recs.append((1, u))
    # Every single byte as host, path, query and fragment character.
    for c in range(256):
        ch = bytes([c])
        recs.append((1, b"http://a" + ch + b"b/"))
        recs.append((1, b"http://a/" + ch))
        recs.append((1, b"http://a/?" + ch))
        recs.append((1, b"http://a/#" + ch))
        recs.append((1, b"http://[::" + ch + b"]/"))
        recs.append((1, b"http://a:" + ch + b"/"))
    for p in range(0, 70000, 1 if not quick else 97):
        recs.append((1, b"http://a:%d/" % p))
    n = 30000 if quick else 400000
    for _ in range(n):
        recs.append((1, rand_url(rng) if rng.random() < 0.5 else rand_url_clean(rng)))
    # Byte mutations of accepted URLs.
    seeds = [u for u in SERVICE_URLS if not isinstance(ref_parse(u), tuple)]
    for _ in range(n // 4):
        s = bytearray(rng.choice(seeds) if rng.random() < 0.3 else rand_url(rng))
        for _ in range(rng.randint(1, 3)):
            k = rng.randint(0, 2)
            i = rng.randint(0, len(s))
            if k == 0:
                s[i:i] = bytes([rng.randint(0, 255)])
            elif k == 1 and i < len(s):
                del s[i]
            elif i < len(s):
                s[i] = rng.randint(0, 255)
        recs.append((1, bytes(s)))
    recs.append((1, b"http://a/" + b"b" * (MAX_INPUT - 9)))
    recs.append((1, b"http://a/" + b"b" * (MAX_INPUT - 8)))
    recs.append((1, b"http://a/?" + b"'" * (MAX_INPUT - 10)))
    # Mutators.
    accepted = [u for u in (rand_url_clean(rng) for _ in range(5000 if quick else 50000))
                if not isinstance(ref_parse(u), tuple)]
    accepted += seeds
    segs = [b"", b".", b"..", b"a", b"a b", b"%2e", b"/", b"\\", b"?", b"#", b"a/b", b"\xc3\xa9", b"\t", b"a\nb",
            b"^`{}|", b"%", b"~*'", b"v1", b"transaction"]
    for _ in range(len(accepted) * 2):
        u = rng.choice(accepted)
        r = ref_parse(u)
        n0 = len(serialization(r))
        cap = rng.choice([n0, n0 + 1, n0 + rng.randint(0, 40), n0 + 200, max(0, n0 - 1), CAP])
        ops = []
        for _ in range(rng.randint(1, 4)):
            op = rng.randint(1, 6)
            if op == 2:
                a = rng.choice(segs) if rng.random() < 0.6 else rand_component(rng).encode("utf-8")
            elif op == 6:
                a = rng.choice([b"/", b"/a/b", b"", b"a", b"/a/../b", b"/a?b", b"/a#b", b"/%2E", b"//x", b"/v1/x/"])
                if rng.random() < 0.5:
                    a = rand_path(rng).encode("utf-8")
            else:
                a = rand_component(rng, "\t\n\r#").encode("utf-8")
            bb = rand_component(rng).encode("utf-8")
            ops.append((op, a, bb))
        recs.append((2, mutate_record(u, cap, ops)))
    # Same origin.
    origins = [b"https://Example.com", b"https://example.com:443/x", b"https://example.com:444/", b"http://example.com/",
               b"HTTPS://EXAMPLE.COM/y?z#w", b"http://[::1]/", b"http://[0::1]:80/", b"http://[::1]:81/",
               b"http://127.0.0.1/", b"http://127.0.0.1:80/", b"https://a.b/c", b"https://a.bc/", b"bad"]
    for a in origins:
        for c in origins:
            recs.append((3, field(a) + field(c)))
    for _ in range(5000 if quick else 50000):
        recs.append((3, field(rng.choice(accepted)) + field(rng.choice(accepted))))
    # Form serializer.
    for c in range(256):
        recs.append((4, field(bytes([c])) + (3).to_bytes(2, "big")))
    for _ in range(5000 if quick else 50000):
        d = bytes(rng.randint(0, 255) for _ in range(rng.randint(0, 40)))
        need = len(form_serialize(d))
        cap = rng.choice([need, max(0, need - 1), need + 5, 3 * len(d), 0])
        recs.append((4, field(d) + cap.to_bytes(2, "big")))
    # Form parser.
    bodies = [b"", b"&", b"&&a", b"a", b"a=", b"=a", b"=", b"a=b=c", b"a+b=c+d", b"%41=%4", b"%zz", b"%e9",
              b"%c3%a9", b"%e0%80", b"%f0%90%80", b"%ed%a0%80", b"%f4%90%80%80", b"%ff", b"x=%C3%28", b"a=1&a=2",
              b"\xc3\xa9=\xe9", b"q=" + b"a" * 4096, b"q=" + b"a" * 4097, b"%" * 10]
    for d in bodies:
        recs.append((5, d))
    for _ in range(20000 if quick else 200000):
        alphabet = b"ab=&+%%%0129cdefCDEF\xc3\xa9\x80\xff"
        d = bytes(rng.choice(alphabet) for _ in range(rng.randint(0, 30)))
        if rng.random() < 0.5:
            d = b"&".join(b"%%%02x%%%02x=%%%02x" % (rng.randint(0, 255), rng.randint(0, 255), rng.randint(0, 255))
                          for _ in range(rng.randint(1, 4)))
        recs.append((5, d))
    return recs


def field(d):
    assert len(d) < 65536
    return len(d).to_bytes(2, "big") + d


def mutate_record(u, cap, ops):
    out = field(u) + cap.to_bytes(2, "big") + bytes([len(ops)])
    for op, a, bb in ops:
        out += bytes([op]) + field(a) + field(bb)
    return out


def parse_mutate_record(d):
    n = int.from_bytes(d[0:2], "big")
    u = d[2:2 + n]
    at = 2 + n
    cap = int.from_bytes(d[at:at + 2], "big")
    count = d[at + 2]
    at += 3
    ops = []
    for _ in range(count):
        op = d[at]
        la = int.from_bytes(d[at + 1:at + 3], "big")
        a = d[at + 3:at + 3 + la]
        at += 3 + la
        lb = int.from_bytes(d[at:at + 2], "big")
        bb = d[at + 2:at + 2 + lb]
        at += 2 + lb
        ops.append((op, a, bb))
    return u, cap, ops


def ref_line(mode, d):
    if mode == 1:
        return url_line(ref_parse(d))
    if mode == 2:
        u, cap, ops = parse_mutate_record(d)
        return mutate_line(u, cap, ops)
    if mode == 3:
        n = int.from_bytes(d[0:2], "big")
        a, c = d[2:2 + n], d[4 + n:]
        ra, rc = ref_parse(a), ref_parse(c)
        oka, okc = not isinstance(ra, tuple), not isinstance(rc, tuple)
        same = oka and okc and ra["origin"] == rc["origin"]
        return "S %s %s %s" % (b(oka), b(okc), b(same))
    if mode == 4:
        n = int.from_bytes(d[0:2], "big")
        data = d[2:2 + n]
        cap = int.from_bytes(d[2 + n:4 + n], "big")
        enc = form_serialize(data)
        if len(enc) > cap:
            return "F 0 0 - 1"
        return "F 1 %d %s 1" % (len(enc), enc.hex() or "-")
    if mode == 5:
        return pairs_line(d)
    raise ValueError(mode)


def encode_records(recs):
    out = bytearray()
    for mode, d in recs:
        assert len(d) < 65535
        out += bytes([mode]) + len(d).to_bytes(2, "big") + d
    return bytes(out)


def independent_checks(recs, show):
    """Python's own parsers on the corpus; returns the number of disagreements."""
    bad = 0
    accepted = 0
    for mode, d in recs:
        if mode == 1:
            r = ref_parse(d)
            if isinstance(r, tuple):
                continue
            accepted += 1
            diffs = cross_check(d, r)
            if diffs:
                bad += 1
                if bad <= show:
                    print("PYTHON DISAGREES %r: %s" % (d, diffs))
        elif mode == 4:
            n = int.from_bytes(d[0:2], "big")
            data = d[2:2 + n]
            py = urllib.parse.quote_plus(data, safe="*").replace("~", "%7E").encode()
            if py != form_serialize(data):
                bad += 1
                if bad <= show:
                    print("PYTHON DISAGREES (form) %r" % data)
        elif mode == 5:
            if not pairs_cross_check(d):
                bad += 1
                if bad <= show:
                    print("PYTHON DISAGREES (parse_qsl) %r" % d)
    return bad, accepted


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--quick", action="store_true")
    ap.add_argument("--seed", type=int, default=20261218)
    ap.add_argument("--show", type=int, default=10)
    args = ap.parse_args()
    if not os.path.exists(BINARY):
        sys.exit("build the harness first: $K --package conformance build")
    rng = random.Random(args.seed)
    recs = corpus(rng, args.quick)
    py_bad, accepted = independent_checks(recs, args.show)
    mismatches = 0
    batch = 50000
    for i in range(0, len(recs), batch):
        part = recs[i:i + batch]
        p = subprocess.run([BINARY], input=encode_records(part), capture_output=True)
        if p.returncode != 0:
            sys.exit("harness exited with %d" % p.returncode)
        lines = p.stdout.decode("latin-1").split("\n")[:-1]
        if len(lines) != len(part):
            sys.exit("harness printed %d lines for %d records" % (len(lines), len(part)))
        for (mode, d), got in zip(part, lines):
            want = ref_line(mode, d)
            if got != want:
                mismatches += 1
                if mismatches <= args.show:
                    print("MISMATCH mode=%d input=%r\n  got  %s\n  want %s" % (mode, d, got, want))
    counts = {}
    for mode, _ in recs:
        counts[mode] = counts.get(mode, 0) + 1
    print("url: %d records (parse %d, %d accepted; mutate %d; origin %d; form serialize %d; form parse %d), "
          "%d mismatches, %d disagreements with Python" % (
              len(recs), counts.get(1, 0), accepted, counts.get(2, 0), counts.get(3, 0), counts.get(4, 0),
              counts.get(5, 0), mismatches, py_bad))
    sys.exit(1 if mismatches or py_bad else 0)


if __name__ == "__main__":
    main()
