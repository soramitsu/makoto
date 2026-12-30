"""Independent Python reference for the http1 codec (RFC 9112, RFC 9110).

Standard library only. Each function mirrors one harness operation and returns
the exact line the Makoto harness prints, so the two can be compared byte for
byte. The rules are written from the RFC grammar (with the strictness choices
recorded in ../NOTES.md), not translated from the Makoto source: character
classes are built from the ABNF alphabets and lines are cut with bytes methods.
"""

import re

CR, LF, SP, HTAB = 13, 10, 32, 9

# Error codes shared with h1_head / h1_framing (see NOTES.md).
E_HEAD_TOO_LARGE = -1
E_LINE_TOO_LONG = -2
E_TOO_MANY_FIELDS = -3
E_BARE_LF = -4
E_BARE_CR = -5
E_CTL = -6
E_METHOD = -7
E_TARGET = -8
E_VERSION = -9
E_VERSION_UNSUPPORTED = -10
E_OBS_FOLD = -11
E_FIELD_NAME = -12
E_STATUS = -13
E_ARGS = -15

E_CONTENT_LENGTH = -20
E_CL_CONFLICT = -21
E_TRANSFER_ENCODING = -22
E_TE_UNSUPPORTED = -23
E_CL_AND_TE = -24
E_BODY_TOO_LARGE = -25

E_CHUNK_SIZE = -30
E_CHUNK_OVERFLOW = -31
E_CHUNK_EXT = -32
E_CHUNK_DELIMITER = -33
E_TRAILER = -34
E_CHUNK_LINE_TOO_LONG = -35
CHUNK_OVERHEAD_SLACK = 1024

MORE = object()

ALPHA = frozenset(range(0x41, 0x5B)) | frozenset(range(0x61, 0x7B))
DIGIT = frozenset(range(0x30, 0x3A))
HEXDIG = DIGIT | frozenset(b"ABCDEFabcdef")
VCHAR = frozenset(range(0x21, 0x7F))
OBS_TEXT = frozenset(range(0x80, 0x100))
TCHAR = ALPHA | DIGIT | frozenset(b"!#$%&'*+-.^_`|~")
# RFC 3986: unreserved, gen-delims without "#", sub-delims, and "%".
UNRESERVED = ALPHA | DIGIT | frozenset(b"-._~")
GEN_DELIMS = frozenset(b":/?#[]@")
SUB_DELIMS = frozenset(b"!$&'()*+,;=")
TARGET = UNRESERVED | (GEN_DELIMS - {ord("#")}) | SUB_DELIMS | {ord("%")}
FIELD_CONTENT = VCHAR | OBS_TEXT | {SP, HTAB}
OWS = frozenset((SP, HTAB))

U64_MAX = (1 << 64) - 1


def fmt(*values):
    return " ".join(str(v) for v in values)


# ---------------------------------------------------------------------------
# Heads


def cut_line(buf, start, end, max_line):
    """Index of the CR ending the line at `start`, MORE, or an error code."""
    window = buf[start:end]
    for offset, b in enumerate(window):
        if b == CR:
            if start + offset + 1 >= end:
                return MORE
            return start + offset if buf[start + offset + 1] == LF else E_BARE_CR
        if b == LF:
            return E_BARE_LF
        if offset >= max_line:
            return E_LINE_TOO_LONG
        if b not in FIELD_CONTENT:
            return E_CTL
    return MORE


def field_line(line, base):
    """Spans of one non-empty field line, or an error code."""
    if line[0] in OWS:
        return E_OBS_FOLD
    name_len = 0
    while name_len < len(line) and line[name_len] in TCHAR:
        name_len += 1
    if name_len == 0 or name_len == len(line) or line[name_len] != ord(":"):
        return E_FIELD_NAME
    value = line[name_len + 1:]
    stripped_left = value.lstrip(b" \t")
    vs = base + name_len + 1 + (len(value) - len(stripped_left))
    ve = vs + len(stripped_left.rstrip(b" \t"))
    return [base, base + name_len, vs, ve]


def fields_section(buf, pos, end, max_line, cap):
    fields = []
    while True:
        c = cut_line(buf, pos, end, max_line)
        if c is MORE or (isinstance(c, int) and c < 0):
            return c, fields
        if c == pos:
            return c + 2, fields
        if len(fields) >= cap:
            return E_TOO_MANY_FIELDS, fields
        spans = field_line(buf[pos:c], pos)
        if isinstance(spans, int):
            return spans, fields
        fields.append(spans)
        pos = c + 2


def version_of(token):
    """1.0 -> 0, 1.1 -> 1, malformed -> E_VERSION, other -> E_VERSION_UNSUPPORTED."""
    m = re.fullmatch(rb"HTTP/([0-9])\.([0-9])", token)
    if not m:
        return E_VERSION
    if m.group(1) == b"1" and m.group(2) in (b"0", b"1"):
        return int(m.group(2))
    return E_VERSION_UNSUPPORTED


def request_line(line, base):
    m = re.match(rb"[" + re.escape(bytes(sorted(TCHAR))) + rb"]+", line)
    if not m or m.end() == len(line) or line[m.end()] != SP:
        return E_METHOD, None
    method_end = m.end()
    t = method_end + 1
    u = t
    while u < len(line) and line[u] in TARGET:
        u += 1
    if u == t or u == len(line) or line[u] != SP:
        return E_TARGET, None
    minor = version_of(line[u + 1:]) if len(line) - (u + 1) == 8 else E_VERSION
    if minor < 0:
        return minor, None
    return 0, [base, base + method_end, base + t, base + u, minor]


def request_head(buf, max_head, max_line, max_fields, field_slots=512):
    end = min(len(buf), max_head)
    more = 0 if len(buf) < max_head else E_HEAD_TOO_LARGE
    cap = min(max_fields, field_slots // 4)
    pos = 0
    while True:
        if pos >= end:
            return fmt(more)
        c = cut_line(buf, pos, end, max_line)
        if c is MORE:
            return fmt(more)
        if c < 0:
            return fmt(c)
        if c > pos:
            break
        pos = c + 2
    err, head = request_line(buf[pos:c], pos)
    if err:
        return fmt(err)
    r, fields = fields_section(buf, c + 2, end, max_line, cap)
    if r is MORE:
        return fmt(more)
    if r < 0:
        return fmt(r)
    flat = [x for f in fields for x in f]
    return fmt(r, *head, len(fields), *flat)


def status_line(line):
    if len(line) < 8 or not re.fullmatch(rb"HTTP/[0-9]\.[0-9]", line[:8]):
        return E_VERSION, None
    if len(line) == 8 or line[8] != SP:
        return E_VERSION, None
    minor = version_of(line[:8])
    if minor < 0:
        return minor, None
    code = line[9:12]
    if len(code) != 3 or not all(b in DIGIT for b in code):
        return E_STATUS, None
    status = int(code)
    if not 100 <= status <= 599:
        return E_STATUS, None
    if len(line) == 12 or line[12] != SP:
        return E_STATUS, None
    return 0, [status, 0, 13, len(line), minor]


def parse_response(buf, max_head, max_line, max_fields, field_slots=512):
    """(result, head, fields) for a response head."""
    end = min(len(buf), max_head)
    more = 0 if len(buf) < max_head else E_HEAD_TOO_LARGE
    cap = min(max_fields, field_slots // 4)
    c = cut_line(buf, 0, end, max_line)
    if c is MORE:
        return more, None, None
    if c < 0:
        return c, None, None
    err, head = status_line(buf[:c])
    if err:
        return err, None, None
    r, fields = fields_section(buf, c + 2, end, max_line, cap)
    if r is MORE:
        return more, None, None
    if r < 0:
        return r, None, None
    return r, head, fields


def parse_request(buf, max_head, max_line, max_fields, field_slots=512):
    line = request_head(buf, max_head, max_line, max_fields, field_slots)
    v = [int(x) for x in line.split()]
    if v[0] <= 0:
        return v[0], None, None
    head = v[1:7]
    flat = v[7:]
    return v[0], head, [flat[i:i + 4] for i in range(0, len(flat), 4)]


def response_head(buf, max_head, max_line, max_fields):
    r, head, fields = parse_response(buf, max_head, max_line, max_fields)
    if r <= 0:
        return fmt(r)
    flat = [x for f in fields for x in f]
    return fmt(r, *head, len(fields), *flat)


# ---------------------------------------------------------------------------
# Framing


def lower_name(buf, f):
    return bytes(buf[f[0]:f[1]]).lower()


def value(buf, f):
    return bytes(buf[f[2]:f[3]])


def framing(buf, fields, minor, max_body):
    """(kind, length) or (error, 0). kind: 0 none, 1 length, 2 chunked."""
    cl = None
    te = False
    for f in fields:
        name = lower_name(buf, f)
        v = value(buf, f)
        if name == b"content-length":
            if not v or len(v) > 64 or not all(b in DIGIT for b in v) or int(v) > U64_MAX:
                return E_CONTENT_LENGTH, 0
            if cl is not None and int(v) != cl:
                return E_CL_CONFLICT, 0
            cl = int(v)
        elif name == b"transfer-encoding":
            if minor == 0 or te:
                return E_TRANSFER_ENCODING, 0
            if v.lower() != b"chunked":
                return E_TE_UNSUPPORTED, 0
            te = True
    if cl is not None and te:
        return E_CL_AND_TE, 0
    if te:
        return 2, 0
    if cl is not None:
        if cl > max_body:
            return E_BODY_TOO_LARGE, 0
        return 1, cl
    return 0, 0


def list_tokens(buf, fields, name):
    out = set()
    for f in fields:
        if lower_name(buf, f) == name:
            for element in value(buf, f).split(b","):
                element = element.strip(b" \t")
                if element:
                    out.add(element.lower())
    return out


def keep_alive(buf, fields, minor):
    tokens = list_tokens(buf, fields, b"connection")
    if b"close" in tokens:
        return 0
    if minor:
        return 1
    return 1 if b"keep-alive" in tokens else 0


def chunked(data, max_body, max_line, max_trailer):
    """One-shot decoder: (result, read, decoded). result 1 done, 0 more, <0 error."""
    out = bytearray()
    n = len(data)
    i = 0

    def more():
        return 0, n, bytes(out)

    excess = 0  # review F3: size-line bytes beyond 16 + 2 * size, carried
    while True:
        size = None
        state = "digits"
        line = 0
        while True:
            if i >= n:
                return more()
            b = data[i]
            i += 1
            if b == LF:
                return E_BARE_LF, i, b""
            if b == CR:
                if size is None:
                    return E_CHUNK_SIZE, i, b""
                if state == "ws":
                    return E_CHUNK_EXT, i, b""
                break
            if line >= max_line:
                return E_CHUNK_LINE_TOO_LONG, i, b""
            line += 1
            if state == "digits":
                if b in HEXDIG:
                    size = int(chr(b), 16) if size is None else size * 16 + int(chr(b), 16)
                    if size > U64_MAX:
                        return E_CHUNK_OVERFLOW, i, b""
                elif size is None:
                    return E_CHUNK_SIZE, i, b""
                elif b in OWS:
                    state = "ws"
                elif b == ord(";"):
                    state = "ext"
                else:
                    return E_CHUNK_SIZE, i, b""
            elif state == "ws":
                if b == ord(";"):
                    state = "ext"
                elif b not in OWS:
                    return E_CHUNK_EXT, i, b""
            elif b not in FIELD_CONTENT:
                return E_CHUNK_EXT, i, b""
        if i >= n:
            return more()
        b = data[i]
        i += 1
        if b != LF:
            return E_BARE_CR, i, b""
        excess = max(0, excess + line - (16 + 2 * size))
        if excess > CHUNK_OVERHEAD_SLACK:
            return E_CHUNK_LINE_TOO_LONG, i, b""
        if size == 0:
            break
        if size > max_body - len(out):
            return E_BODY_TOO_LARGE, i, b""
        piece = data[i:i + size]
        out += piece
        i += len(piece)
        if len(piece) < size:
            return more()
        for want in (CR, LF):
            if i >= n:
                return more()
            b = data[i]
            i += 1
            if b != want:
                return E_CHUNK_DELIMITER, i, b""
    used = 0
    while True:
        if i >= n:
            return more()
        b = data[i]
        i += 1
        if b == CR:
            if i >= n:
                return more()
            b = data[i]
            i += 1
            if b != LF:
                return E_BARE_CR, i, b""
            return 1, i, bytes(out)
        state = "first"
        while True:
            if used >= max_trailer:
                return E_TRAILER, i, b""
            used += 1
            if state == "first":
                if b == LF:
                    return E_BARE_LF, i, b""
                if b not in TCHAR:
                    return E_TRAILER, i, b""
                state = "name"
            elif state == "name":
                if b == LF:
                    return E_BARE_LF, i, b""
                if b == ord(":"):
                    state = "value"
                elif b not in TCHAR:
                    return E_TRAILER, i, b""
            elif state == "value":
                if b == LF:
                    return E_BARE_LF, i, b""
                if b == CR:
                    state = "lf"
                elif b not in FIELD_CONTENT:
                    return E_TRAILER, i, b""
            else:
                if b != LF:
                    return E_BARE_CR, i, b""
                break
            if i >= n:
                return more()
            b = data[i]
            i += 1


def chunk_report(result, read, decoded):
    if result < 0:
        return fmt(result)
    if result == 1:
        return fmt(result, read, len(decoded), decoded.hex() or "-")
    return fmt(result, read, len(decoded))


def chunked_split(data, step, max_body, max_line, max_trailer):
    return chunk_report(*chunked(data, max_body, max_line, max_trailer))


def body_report(buf, r, kind, length, max_body, limits):
    rest = bytes(buf[r:])
    if kind == 1:
        if len(rest) >= length:
            return " full " + (rest[:length].hex() or "-")
        return " partial " + str(len(rest))
    if kind == 2:
        return " " + chunk_report(*chunked(rest, max_body, limits & 0xFFFF, limits >> 16))
    if kind == 3:
        return " close " + (rest.hex() or "-")
    return ""


def request_message(buf, max_head, max_fields, max_body, limits):
    r, head, fields = parse_request(buf, max_head, 4096, max_fields)
    if r <= 0:
        return fmt(r)
    kind, length = framing(buf, fields, head[4], max_body)
    ka = keep_alive(buf, fields, head[4])
    line = fmt(r, kind, length, ka, host_rule(buf, fields, head[4]),
               1 if b"100-continue" in list_tokens(buf, fields, b"expect") else 0)
    if kind < 0:
        return line
    return line + body_report(buf, r, kind, length, max_body, limits)


def response_message(buf, max_head, flags, max_body, limits):
    r, head, fields = parse_response(buf, max_head, 4096, 64)
    if r <= 0:
        return fmt(r)
    status, minor = head[0], head[4]
    if flags & 1 or 100 <= status < 200 or status in (204, 304):
        kind, length = 0, 0
    else:
        kind, length = framing(buf, fields, minor, max_body)
        if kind == 0:
            kind = 3
    ka = keep_alive(buf, fields, minor)
    line = fmt(r, kind, length, ka)
    if kind < 0:
        return line
    return line + body_report(buf, r, kind, length, max_body, limits)


# ---------------------------------------------------------------------------
# Field utilities

E_HOST = -26

TOKEN_RE = rb"[" + re.escape(bytes(sorted(TCHAR))) + rb"]+"
QUOTED_RE = rb'"(?:[\t \x21\x23-\x5b\x5d-\x7e\x80-\xff]|\\[\t \x21-\x7e\x80-\xff])*"'
PARAM_RE = rb"[ \t]*;[ \t]*(?:" + TOKEN_RE + rb"=(?:" + TOKEN_RE + rb"|" + QUOTED_RE + rb"))?"
MEDIA_RE = re.compile(rb"(" + TOKEN_RE + rb")/(" + TOKEN_RE + rb")(?:" + PARAM_RE + rb")*", re.S)
HOST_RE = re.compile(
    rb"(?:\[[0-9A-Fa-f:.]+\]|(?:[A-Za-z0-9\-._~!$&'()*+,;=]|%[0-9A-Fa-f]{2})*)(?::([0-9]{1,5}))?",
    re.S,
)


def has_token(v, token):
    return any(e.strip(b" \t").lower() == token for e in v.split(b",") if e.strip(b" \t"))


def media(v):
    m = MEDIA_RE.fullmatch(v)
    if not m:
        return None
    return [m.start(1), m.end(1), m.start(2), m.end(2)]


def host_ok(v):
    m = HOST_RE.fullmatch(v)
    return bool(m) and (m.group(1) is None or int(m.group(1)) <= 65535)


def host_rule(buf, fields, minor):
    hosts = [i for i, f in enumerate(fields) if lower_name(buf, f) == b"host"]
    if len(hosts) > 1:
        return E_HOST
    if not hosts:
        return E_HOST if minor == 1 else -1
    return hosts[0] if host_ok(value(buf, fields[hosts[0]])) else E_HOST


def bearer(v):
    if v[:7] == b"Bearer " and len(v) > 7 and all(0x21 <= b <= 0x7E for b in v[7:]):
        return 7
    return -1


def authorization(v):
    if any(b not in VCHAR and b not in OWS for b in v):
        return None
    parts = [(m.start(), m.end()) for m in re.finditer(rb"[^ \t]+", v)]
    if len(parts) != 2:
        return None
    return [parts[0][0], parts[0][1], parts[1][0], parts[1][1]]


def field_utilities(v, _unused=0):
    out = [1 if has_token(v, b"close") else 0, 1 if has_token(v, b"chunked") else 0]
    mt = media(v)
    out += [1] + mt if mt else [0]
    lowered = None if mt is None else (v[mt[0]:mt[1]].lower(), v[mt[2]:mt[3]].lower())
    out.append(1 if lowered == (b"application", b"json") else 0)
    out.append(1 if lowered and (lowered[1] == b"json" or lowered[1].endswith(b"+json")) else 0)
    out.append(bearer(v))
    auth = authorization(v)
    out += [1] + auth if auth else [0]
    out.append(1 if host_ok(v) else 0)
    if re.fullmatch(rb"[0-9]{1,64}", v) and int(v) <= U64_MAX:
        out += [0, int(v)]
    else:
        out.append(E_CONTENT_LENGTH)
    return fmt(*out)


# ---------------------------------------------------------------------------
# Target utilities

E_PCT = -40
E_PCT_SLASH = -41
E_PCT_CTL = -42
E_OUT = -43

PATTERNS = [
    b"/healthz",
    b"/redemptions/{operation_id}/maker",
    b"/v1/kyc/submissions/{submissionId}",
    b"/validation-fee/accounts/{account_id}/statement/head",
    b"/{a}/{b}",
    b"/v1/{x}",
    b"/{a}{b}",
    b"/a/{b",
    b"/{a}/{b}/{c}",
    b"/x/{}",
]
NAMES = [b"id", b"page", b"a b", b"q"]


def target_form(t):
    if t == b"*":
        return 4
    if t[:1] == b"/":
        return 1
    if re.match(rb"[A-Za-z][A-Za-z0-9+.\-]*://", t):
        return 2
    if t and all(b in TARGET and b not in b"/?@" for b in t):
        return 3
    return -1


def pct(seg, plus, slash, ctl, cap):
    out = bytearray()
    i = 0
    while i < len(seg):
        b = seg[i]
        if b == ord("%"):
            if i + 2 >= len(seg):
                return E_PCT, None
            if seg[i + 1] not in HEXDIG or seg[i + 2] not in HEXDIG:
                return E_PCT, None
            b = int(seg[i + 1:i + 3], 16)
            if b == 0x2F and not slash:
                return E_PCT_SLASH, None
            if (b < 0x20 or b == 0x7F) and not ctl:
                return E_PCT_CTL, None
            i += 3
        else:
            if b == ord("+") and plus:
                b = SP
            i += 1
        if len(out) >= cap:
            return E_OUT, None
        out.append(b)
    return len(out), bytes(out)


def query_lookup(t, qs, qe, name):
    count = 0
    first = None
    p = qs
    while p <= qe:
        q = t.find(b"&", p, qe)
        if q < 0:
            q = qe
        if q > p:
            eq = t.find(b"=", p, q)
            ne, vs = (q, q) if eq < 0 else (eq, eq + 1)
            r, decoded = pct(t[p:ne], True, True, True, 1 << 30)
            if r < 0:
                return E_PCT, None
            if decoded == name:
                count += 1
                if first is None:
                    first = (vs, q)
        p = q + 1
    return count, first


def route(pattern, t, s, e, slots):
    """Match left to right; a malformed `{` part is reported when matching reaches it."""
    caps = []
    i, k = 0, s
    while i < len(pattern) or k < e:
        if i == len(pattern) or k == e:
            return -1, None
        if pattern[i] == ord("{"):
            j = pattern.find(b"}", i + 1)
            if j < 0 or j == i + 1:
                return -15, None
            if j + 1 < len(pattern) and pattern[j + 1] != ord("/"):
                return -15, None
            q = k
            while q < e and t[q] != ord("/"):
                q += 1
            if q == k:
                return -1, None
            if len(caps) + 2 > slots:
                return -2, None
            caps += [k, q]
            i, k = j + 1, q
        else:
            if pattern[i] != t[k]:
                return -1, None
            i, k = i + 1, k + 1
    return len(caps) // 2, caps


def target_utilities(t, pattern_index, name_index, cap=4096):
    cap = min(cap, 4096)
    pe = t.find(b"?")
    if pe < 0:
        pe = len(t)
    out = [pe, target_form(t)]
    r, decoded = pct(t[:pe], False, False, False, cap)
    out += [r, decoded.hex() or "-"] if r >= 0 else [r]
    qs = pe + 1 if pe < len(t) else len(t)
    r, decoded = pct(t[qs:], True, True, False, cap)
    out += [r, decoded.hex() or "-"] if r >= 0 else [r]
    count, first = query_lookup(t, qs, len(t), NAMES[name_index % len(NAMES)])
    out += [count] + list(first) if first else [count]
    r, caps = route(PATTERNS[pattern_index % len(PATTERNS)], t, 0, pe, 4)
    out += [r] + caps if r > 0 else [r]
    return fmt(*out)


# ---------------------------------------------------------------------------
# Writer

REASONS = {
    100: b"Continue", 101: b"Switching Protocols", 200: b"OK", 201: b"Created",
    202: b"Accepted", 203: b"Non Authoritative Information", 204: b"No Content",
    205: b"Reset Content", 206: b"Partial Content", 300: b"Multiple Choices",
    301: b"Moved Permanently", 302: b"Found", 303: b"See Other", 304: b"Not Modified",
    307: b"Temporary Redirect", 308: b"Permanent Redirect", 400: b"Bad Request",
    401: b"Unauthorized", 402: b"Payment Required", 403: b"Forbidden", 404: b"Not Found",
    405: b"Method Not Allowed", 406: b"Not Acceptable", 408: b"Request Timeout",
    409: b"Conflict", 410: b"Gone", 411: b"Length Required", 412: b"Precondition Failed",
    413: b"Payload Too Large", 414: b"URI Too Long", 415: b"Unsupported Media Type",
    416: b"Range Not Satisfiable", 417: b"Expectation Failed", 421: b"Misdirected Request",
    422: b"Unprocessable Entity", 423: b"Locked", 425: b"Too Early",
    426: b"Upgrade Required", 428: b"Precondition Required", 429: b"Too Many Requests",
    431: b"Request Header Fields Too Large", 451: b"Unavailable For Legal Reasons",
    500: b"Internal Server Error", 501: b"Not Implemented", 502: b"Bad Gateway",
    503: b"Service Unavailable", 504: b"Gateway Timeout", 505: b"HTTP Version Not Supported",
}
METHODS = [b"GET", b"POST", b"PUT", b"DELETE", b"BAD METHOD", b""]
WRITE_TARGET = b"/v1/x?y=1"
E_WRITE_SPACE, E_WRITE_STATUS, E_WRITE_NAME, E_WRITE_VALUE = -50, -51, -52, -53
E_WRITE_BODY, E_WRITE_METHOD, E_WRITE_TARGET = -54, -55, -56


def no_body_status(status):
    return 100 <= status < 200 or status in (204, 304)


def value_ok(v):
    if v and (v[0] in OWS or v[-1] in OWS):
        return False
    return all(b in FIELD_CONTENT for b in v)


def length_section(body):
    return b"content-length: " + str(len(body)).encode() + b"\r\n\r\n" + body


def build(p0, mode, value, body, cap=None):
    """(error, bytes) for the message the writer should produce. With `cap`, each step
    (start line, field, end of head and body) must fit in `cap` bytes so far, as the
    fixed-buffer writers check it step by step."""
    def fits(msg):
        return cap is None or len(msg) <= cap

    if mode & 2:
        method = METHODS[p0 % len(METHODS)]
        if not method or any(b not in TCHAR for b in method):
            return E_WRITE_METHOD, None
        msg = method + b" " + WRITE_TARGET + b" HTTP/1.1\r\n"
    else:
        if not 100 <= p0 <= 599:
            return E_WRITE_STATUS, None
        msg = b"HTTP/1.1 " + b"%03d" % p0 + b" " + REASONS.get(p0, b"") + b"\r\n"
    if not fits(msg):
        return E_WRITE_SPACE, None
    if not value_ok(value):
        return E_WRITE_VALUE, None
    msg += b"x-trace: " + value + b"\r\n"
    if not fits(msg):
        return E_WRITE_SPACE, None
    if mode & 2:
        msg += length_section(body) if (mode & 4 or body) else b"\r\n"
    else:
        if no_body_status(p0):
            if body:
                return E_WRITE_BODY, None
            msg += b"\r\n"
        else:
            msg += length_section(body)
    if not fits(msg):
        return E_WRITE_SPACE, None
    return 0, msg


def writer(data, p0, mode, cap=70000, split=0):
    split = min(split, len(data))
    value, body = bytes(data[:split]), bytes(data[split:])
    err, msg = build(p0, mode, value, body, None if mode & 1 else min(cap, 65535))
    if err:
        return "fail" if mode & 1 else fmt(err)
    line = fmt("ok", len(msg), msg.hex())
    if mode & 2:
        r, head, fields = parse_request(msg, 70000, 4096, 64)
        if r <= 0:
            return line + " " + fmt(r)
        kind, length = framing(msg, fields, head[4], U64_MAX)
        tag = 0
    else:
        r, head, fields = parse_response(msg, 70000, 4096, 64)
        if r <= 0:
            return line + " " + fmt(r)
        tag = head[0]
        if no_body_status(tag):
            kind, length = 0, 0
        else:
            kind, length = framing(msg, fields, head[4], U64_MAX)
            if kind == 0:
                kind = 3
    same = msg[r:r + length] == body and r + length == len(msg) if kind == 1 else r == len(msg)
    return line + " " + fmt(r, tag, kind, length, "same" if same else "diff")


# ---------------------------------------------------------------------------
# CORS (actix-cors 0.7.2 as the services configure it)

E_CORS_MISSING_ORIGIN = -60
E_CORS_ORIGIN_NOT_ALLOWED = -61
E_CORS_METHOD_NOT_ALLOWED = -63
E_CORS_BAD_HEADERS = -64
E_CORS_HEADERS_NOT_ALLOWED = -65

ALL_METHODS = b"GET, POST, PUT, PATCH, DELETE, OPTIONS"
CORS_CONFIGS = [
    # origins, any_origin, methods, any_header, headers, max_age, credentials, expose
    (b"https://wallet.niue.test, https://admin.niue.test", False, ALL_METHODS, True, b"",
     3600, False, b"content-type"),
    (b"https://operator.niue.test", False, b"GET, POST, PUT, OPTIONS", False,
     b"authorization, content-type, x-request-id, x-correlation-id, idempotency-key",
     600, False, b""),
    (b"", False, b"", False, b"", 0, False, b""),
    (b"", True, ALL_METHODS, True, b"", 3600, False, b"content-type"),
    (b"https://wallet.niue.test", False, b"GET, POST", False, b"content-type", 0, True,
     b"x-request-id"),
]
VARY = b"Origin, Access-Control-Request-Method, Access-Control-Request-Headers"


def elements(lst):
    return [e.strip() for e in lst.split(b",") if e.strip()]


def first_value(buf, fields, name):
    for i, f in enumerate(fields):
        if lower_name(buf, f) == name:
            return i, value(buf, f)
    return -1, None


def is_token(v):
    return bool(v) and all(b in TCHAR for b in v)


def hline(name, v):
    return name + b": " + v + b"\r\n"


def cors(buf, config):
    origins, any_origin, methods, any_header, headers, max_age, cred, expose = \
        CORS_CONFIGS[config % len(CORS_CONFIGS)]
    r, head, fields = parse_request(buf, 8192, 4096, 64)
    if r <= 0:
        return fmt(r)
    method = bytes(buf[head[0]:head[1]])
    oi, origin = first_value(buf, fields, b"origin")
    _, acrm = first_value(buf, fields, b"access-control-request-method")
    _, acrh = first_value(buf, fields, b"access-control-request-headers")
    if method == b"OPTIONS" and acrm is not None and is_token(acrm):
        if not any_origin:
            if origin is None:
                return fmt(E_CORS_MISSING_ORIGIN)
            if origin not in elements(origins):
                return fmt(E_CORS_ORIGIN_NOT_ALLOWED)
        if acrm not in elements(methods):
            return fmt(E_CORS_METHOD_NOT_ALLOWED)
        if not any_header and acrh is not None:
            if any(not (0x20 <= b <= 0x7E or b == HTAB) for b in acrh):
                return fmt(E_CORS_BAD_HEADERS)
            names = [e.strip(b" \t") for e in acrh.split(b",")]
            if not all(is_token(n) for n in names):
                return fmt(E_CORS_BAD_HEADERS)
            allowed = [e.lower() for e in elements(headers)]
            if not all(n.lower() in allowed for n in names):
                return fmt(E_CORS_HEADERS_NOT_ALLOWED)
        out = b""
        if origin is not None:
            out += hline(b"access-control-allow-origin", origin)
        if methods:
            out += hline(b"access-control-allow-methods", methods)
        if any_header:
            if acrh is not None:
                out += hline(b"access-control-allow-headers", acrh)
        elif headers:
            out += hline(b"access-control-allow-headers", headers)
        if cred:
            out += hline(b"access-control-allow-credentials", b"true")
        if max_age:
            out += hline(b"access-control-max-age", str(max_age).encode())
        out += hline(b"vary", VARY)
        return fmt(1, out.hex())
    idx = oi if origin is not None and (any_origin or origin in elements(origins)) else -1
    out = b""
    if idx >= 0:
        out += hline(b"access-control-allow-origin", origin)
    if expose:
        out += hline(b"access-control-expose-headers", expose)
    if cred:
        out += hline(b"access-control-allow-credentials", b"true")
    out += hline(b"vary", VARY)
    return fmt(0, idx, out.hex())
