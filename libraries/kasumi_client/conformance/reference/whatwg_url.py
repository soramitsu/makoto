"""The part of url 2.5.9 / idna 1.1.0 that profile.rs depends on.

profile.rs only accepts `https` URLs, so only the special-scheme branch of
the WHATWG parser is modelled; any other scheme answers "not https", which
profile.rs refuses either way. Sources (cargo registry):

  url-2.5.9/src/parser.rs   parse_url, parse_scheme, after_double_slash,
                            parse_userinfo, parse_host_and_port, parse_host,
                            parse_port, parse_path_start, parse_path
  url-2.5.9/src/host.rs:92-121   Host::parse_cow
  url-2.5.9/src/host.rs:186-273  Display, IPv6 compression
  url-2.5.9/src/host.rs:275-512  ends_in_a_number, IPv4 and IPv6 parsers
  idna-1.1.0/src/uts46.rs:118-230, 1049-1540, punycode.rs:160-304

Exact for hosts that are ASCII after percent-decoding and contain no label
starting with "xn--" (any case). For "xn--" labels and for non-ASCII hosts
the UTS 46 mapping and validity tables are approximated with Python's
unicodedata (see APPROXIMATE below); the harness avoids generating them.
"""

import unicodedata


class UrlError(Exception):
    pass


APPROXIMATE = []  # hosts that went through an approximated IDNA path


def _bad(why):
    raise UrlError(why)


# --- IDNA ---------------------------------------------------------------

_DENY = set(range(0x21)) | {0x7F} | set(b"%#/:<>?@[\\]^|")


def _punycode_decode(label):
    """idna punycode.rs:166-264 for u8 input (InternalCaller)."""
    BASE, TMIN, TMAX, SKEW, DAMP = 36, 1, 26, 38, 700
    pos = label.rfind(b"-")
    if pos >= 0:
        base = label[:pos]
        rest = label[pos + 1:] if pos > 0 else label
    else:
        base, rest = b"", label
    out = [chr(c).lower() for c in base]
    insertions = []
    length = len(base)
    n, bias, i = 128, 72, 0
    U32 = (1 << 32) - 1

    def adapt(delta, points, first):
        delta = delta // (DAMP if first else 2)
        delta += delta // points
        k = 0
        while delta > ((BASE - TMIN) * TMAX) // 2:
            delta //= BASE - TMIN
            k += BASE
        return k + (((BASE - TMIN + 1) * delta) // (delta + SKEW))

    it = iter(rest)
    while True:
        previous = i
        weight, k = 1, BASE
        byte = next(it, None)
        if byte is None:
            break
        while True:
            if 0x30 <= byte <= 0x39:
                digit = byte - 0x30 + 26
            elif 0x41 <= byte <= 0x5A:
                digit = byte - 0x41
            elif 0x61 <= byte <= 0x7A:
                digit = byte - 0x61
            else:
                _bad("punycode digit")
            product = digit * weight
            if product > U32 or i + product > U32:
                _bad("punycode overflow")
            i += product
            t = TMIN if k <= bias else (TMAX if k >= bias + TMAX else k - bias)
            if digit < t:
                break
            weight *= BASE - t
            if weight > U32:
                _bad("punycode overflow")
            k += BASE
            byte = next(it, None)
            if byte is None:
                _bad("punycode truncated")
        bias = adapt(i - previous, length + 1, previous == 0)
        n += i // (length + 1)
        if n > U32:
            _bad("punycode overflow")
        i %= length + 1
        if n > 0x10FFFF or 0xD800 <= n <= 0xDFFF:
            _bad("punycode code point")
        for index in range(len(insertions)):
            if insertions[index][0] >= i:
                insertions[index] = (insertions[index][0] + 1, insertions[index][1])
        insertions.append((i, chr(n)))
        length += 1
        i += 1
    insertions.sort(key=lambda x: x[0])
    result = []
    base_iter = iter(out)
    inserted = 0
    position = 0
    total = len(out) + len(insertions)
    while position < total:
        if inserted < len(insertions) and insertions[inserted][0] == position:
            result.append(insertions[inserted][1])
            inserted += 1
        else:
            result.append(next(base_iter))
        position += 1
    return "".join(result)


_IGNORED = ({0x00AD, 0x034F, 0x200B, 0x2060, 0x2064, 0xFEFF}
            | set(range(0x180B, 0x1810)) | set(range(0xFE00, 0xFE10))
            | set(range(0x1BCA0, 0x1BCA4)) | set(range(0xE0100, 0xE01F0)))
_BAD_CATEGORIES = {"Cc", "Cf", "Cn", "Co", "Cs", "Zs", "Zl", "Zp"}


def _valid_unicode_label(label):
    """Approximation of UTS 46 validity (status valid, NFC, no leading mark,
    ContextJ by virama only, no deny-listed ASCII)."""
    if unicodedata.normalize("NFC", label) != label:
        return False
    for c in label:
        o = ord(c)
        if o < 0x80:
            if o in _DENY or 0x41 <= o <= 0x5A or c == ".":
                return False
            continue
        if c in ("\u200c", "\u200d"):
            continue
        if unicodedata.category(c) in _BAD_CATEGORIES:
            return False
        if unicodedata.normalize("NFKC", c.lower()) != c:
            return False
    if label and unicodedata.category(label[0]).startswith("M"):
        return False
    for index, c in enumerate(label):
        if c in ("\u200c", "\u200d"):
            if index == 0 or unicodedata.combining(label[index - 1]) != 9:
                return False
    return True


def _bidi_ok(labels):
    """Approximation of the RFC 5893 rules idna applies when any label is RTL."""
    classes = [[unicodedata.bidirectional(c) for c in label] for label in labels]
    if not any(bc in ("R", "AL", "AN") for label in classes for bc in label):
        return True
    for label in classes:
        if not label:
            continue
        first = label[0]
        if first not in ("L", "R", "AL"):
            return False
        trimmed = list(label)
        while len(trimmed) > 1 and trimmed[-1] == "NSM":
            trimmed.pop()
        last = trimmed[-1]
        if first == "L":
            allowed = {"L", "EN", "ES", "CS", "ET", "ON", "BN", "NSM"}
            if last not in ("L", "EN") or any(bc not in allowed for bc in label):
                return False
        else:
            allowed = {"R", "AL", "AN", "EN", "ES", "CS", "ET", "ON", "BN", "NSM"}
            if last not in ("R", "AL", "EN", "AN") or any(bc not in allowed for bc in label):
                return False
            if "EN" in label and "AN" in label:
                return False
    return True


def domain_to_ascii(data):
    """idna::domain_to_ascii_from_cow(.., AsciiDenyList::URL), Hyphens::Allow,
    DnsLength::Ignore. Returns the ASCII host text."""
    if all(b < 0x80 for b in data) and not any(
            label[:4].lower() == b"xn--" for label in data.split(b".")):
        out = []
        for b in data:
            if 0x41 <= b <= 0x5A:
                out.append(b + 0x20)
            elif b in _DENY:
                _bad("forbidden domain code point")
            else:
                out.append(b)
        return bytes(out).decode("ascii")
    APPROXIMATE.append(bytes(data))
    if all(b < 0x80 for b in data):
        text = data.decode("ascii")
    else:
        try:
            text = data.decode("utf-8")
        except UnicodeDecodeError:
            _bad("invalid UTF-8 host")
        mapped = []
        for c in text:
            if ord(c) in _IGNORED:
                continue
            if c in ("\u3002", "\uff0e", "\uff61"):
                mapped.append(".")
                continue
            mapped.append(c if ord(c) < 0x80 else unicodedata.normalize("NFKC", c.lower()))
        text = unicodedata.normalize("NFC", "".join(mapped))
    labels_out = []
    unicode_labels = []
    for label in text.split("."):
        raw = label.encode("utf-8")
        if all(b < 0x80 for b in raw):
            if raw[:4].lower() == b"xn--":
                if raw.endswith(b"-") or len(raw) - 4 > 2000:
                    _bad("punycode precondition")
                decoded = _punycode_decode(raw[4:])
                if not _valid_unicode_label(decoded):
                    _bad("invalid punycode label")
                unicode_labels.append(decoded)
                labels_out.append(label.lower())
            else:
                for b in raw:
                    if b in _DENY and not 0x41 <= b <= 0x5A:
                        _bad("forbidden domain code point")
                lowered = label.lower()
                unicode_labels.append(lowered)
                labels_out.append(lowered)
        else:
            if not _valid_unicode_label(label):
                _bad("invalid unicode label")
            unicode_labels.append(label)
            labels_out.append("xn--" + label.encode("punycode").decode("ascii"))
    if not _bidi_ok(unicode_labels):
        _bad("bidi rule")
    return ".".join(labels_out)


# --- Hosts ----------------------------------------------------------------

def _percent_decode(text):
    data = text.encode("utf-8")
    out = bytearray()
    i = 0
    hexdigits = b"0123456789abcdefABCDEF"
    while i < len(data):
        if data[i] == 0x25 and i + 2 < len(data) and data[i + 1] in hexdigits \
                and data[i + 2] in hexdigits:
            out.append(int(data[i + 1:i + 3], 16))
            i += 3
        else:
            out.append(data[i])
            i += 1
    return bytes(out)


def _ipv4_number(text):
    """host.rs:297-330: int, None (u32 overflow) or raises ValueError."""
    if not text:
        raise ValueError()
    radix = 10
    if text.startswith(("0x", "0X")):
        text = text[2:]
        radix = 16
    elif len(text) >= 2 and text.startswith("0"):
        text = text[1:]
        radix = 8
    if not text:
        return 0
    allowed = {8: "01234567", 10: "0123456789", 16: "0123456789abcdefABCDEF"}[radix]
    if any(c not in allowed for c in text):
        raise ValueError()
    value = int(text, radix)
    return value if value <= 0xFFFFFFFF else None


def _ends_in_a_number(domain):
    parts = domain.split(".")
    last = parts[-1]
    if last == "":
        if len(parts) == 1:
            return False
        last = parts[-2]
    if last and all("0" <= c <= "9" for c in last):
        return True
    try:
        _ipv4_number(last)
        return True
    except ValueError:
        return False


def _ipv4(domain):
    parts = domain.split(".")
    if parts[-1] == "":
        parts.pop()
    if len(parts) > 4:
        _bad("ipv4 parts")
    numbers = []
    for part in parts:
        try:
            value = _ipv4_number(part)
        except ValueError:
            _bad("ipv4 number")
        if value is None:
            _bad("ipv4 overflow")
        numbers.append(value)
    last = numbers.pop()
    if last > 0xFFFFFFFF >> (8 * len(numbers)):
        _bad("ipv4 range")
    if any(x > 255 for x in numbers):
        _bad("ipv4 part range")
    for counter, value in enumerate(numbers):
        last += value << (8 * (3 - counter))
    return ".".join(str((last >> s) & 255) for s in (24, 16, 8, 0))


def _ipv6(text):
    """host.rs:364-512 (byte semantics)."""
    data = text.encode("utf-8")
    n = len(data)
    pieces = [0] * 8
    pp = 0
    compress = None
    i = 0
    is_v4 = False
    if n < 2:
        _bad("ipv6")
    if data[0] == 0x3A:
        if data[1] != 0x3A:
            _bad("ipv6")
        i = 2
        pp = 1
        compress = 1
    hexval = lambda b: int(chr(b), 16) if chr(b) in "0123456789abcdefABCDEF" else None
    while i < n:
        if pp == 8:
            _bad("ipv6")
        if data[i] == 0x3A:
            if compress is not None:
                _bad("ipv6")
            i += 1
            pp += 1
            compress = pp
            continue
        start = i
        end = min(n, start + 4)
        value = 0
        while i < end:
            d = hexval(data[i])
            if d is None:
                break
            value = value * 16 + d
            i += 1
        if i < n:
            if data[i] == 0x2E:
                if i == start:
                    _bad("ipv6")
                i = start
                if pp > 6:
                    _bad("ipv6")
                is_v4 = True
            elif data[i] == 0x3A:
                i += 1
                if i == n:
                    _bad("ipv6")
            else:
                _bad("ipv6")
        if is_v4:
            break
        pieces[pp] = value
        pp += 1
    if is_v4:
        if pp > 6:
            _bad("ipv6")
        seen = 0
        while i < n:
            if seen > 0:
                if seen < 4 and data[i] == 0x2E:
                    i += 1
                else:
                    _bad("ipv6")
            piece = None
            while i < n and 0x30 <= data[i] <= 0x39:
                digit = data[i] - 0x30
                if piece is None:
                    piece = digit
                elif piece == 0:
                    _bad("ipv6")
                else:
                    piece = piece * 10 + digit
                    if piece > 255:
                        _bad("ipv6")
                i += 1
            if piece is None:
                _bad("ipv6")
            pieces[pp] = pieces[pp] * 0x100 + piece
            seen += 1
            if seen in (2, 4):
                pp += 1
        if seen != 4:
            _bad("ipv6")
    if i < n:
        _bad("ipv6")
    if compress is not None:
        swaps = pp - compress
        pp = 7
        while swaps > 0:
            a, b = pp, compress + swaps - 1
            pieces[a], pieces[b] = pieces[b], pieces[a]
            swaps -= 1
            pp -= 1
    elif pp != 8:
        _bad("ipv6")
    return pieces


def _ipv6_text(pieces):
    longest, longest_len, start = -1, -1, -1
    for index in range(9):
        if index < 8 and pieces[index] == 0:
            if start < 0:
                start = index
        else:
            if start >= 0 and index - start > longest_len:
                longest, longest_len = start, index - start
            start = -1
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
        out += "%x" % pieces[i]
        if i < 7:
            out += ":"
        i += 1
    return "[" + out + "]"


def parse_host(text):
    """Host::parse_cow; returns the serialised host."""
    if text.startswith("["):
        if not text.endswith("]"):
            _bad("ipv6 bracket")
        return _ipv6_text(_ipv6(text[1:-1]))
    domain = domain_to_ascii(_percent_decode(text))
    if domain == "":
        _bad("empty host")
    if _ends_in_a_number(domain):
        return _ipv4(domain)
    return domain


# --- URL ------------------------------------------------------------------

class Url:
    __slots__ = ("scheme", "credentials", "host", "port", "path", "query", "fragment")

    def to_string(self):
        port = "" if self.port is None else ":%d" % self.port
        path = "/" + "/".join(self.path)
        return "%s://%s%s%s" % (self.scheme, self.host, port, path)


_DOUBLE_DOT = {"..", ".%2e", "%2e.", "%2e%2e"}
_SINGLE_DOT = {".", "%2e"}


def parse(value):
    """Url::parse. Returns Url, or None for a valid-or-invalid non-https URL.
    Raises UrlError for a parse failure of an https URL."""
    text = value.strip("".join(chr(c) for c in range(0x21)))
    text = text.replace("\t", "").replace("\n", "").replace("\r", "")
    # scheme state
    if not text or not ("a" <= text[0].lower() <= "z" and text[0].isascii()):
        _bad("relative URL without a base")
    i = 0
    while i < len(text) and text[i].isascii() and (text[i].isalnum() or text[i] in "+-."):
        i += 1
    if i >= len(text) or text[i] != ":":
        _bad("relative URL without a base")
    if text[:i].lower() != "https":
        return None
    rest = text[i + 1:]
    # special authority slashes / ignore slashes
    j = 0
    while j < len(rest) and rest[j] in "/\\":
        j += 1
    rest = rest[j:]
    # userinfo
    last_at = None
    for index, c in enumerate(rest):
        if c in "/?#\\":
            break
        if c == "@":
            last_at = index
    url = Url()
    url.scheme = "https"
    url.credentials = False
    if last_at is not None:
        userinfo = rest[:last_at]
        rest = rest[last_at + 1:]
        if last_at == 0 and rest[:1] in ("/", "?", "#", "\\") and rest:
            _bad("empty host")
        url.credentials = userinfo not in ("", ":")
    # host
    inside = False
    k = 0
    while k < len(rest):
        c = rest[k]
        if c == ":" and not inside:
            break
        if c in "\\/?#":
            break
        if c == "[":
            inside = True
        elif c == "]":
            inside = False
        k += 1
    host_text = rest[:k]
    rest = rest[k:]
    if host_text == "":
        _bad("empty host")
    url.host = parse_host(host_text)
    # port
    url.port = None
    if rest.startswith(":"):
        rest = rest[1:]
        port = 0
        digits = False
        m = 0
        while m < len(rest):
            c = rest[m]
            if "0" <= c <= "9":
                port = port * 10 + int(c)
                if port > 65535:
                    _bad("invalid port")
                digits = True
            elif c not in "/\\?#":
                _bad("invalid port")
            else:
                break
            m += 1
        rest = rest[m:]
        url.port = port if digits and port != 443 else None
    # path start
    if rest[:1] in ("/", "\\"):
        rest = rest[1:]
    end = len(rest)
    for index, c in enumerate(rest):
        if c in "?#":
            end = index
            break
    path_text, tail = rest[:end], rest[end:]
    path = []
    segments = path_text.replace("\\", "/").split("/")
    for index, segment in enumerate(segments):
        last = index == len(segments) - 1
        lowered = segment.lower()
        if lowered in _DOUBLE_DOT:
            if path:
                path.pop()
            if last:
                path.append("")
        elif lowered in _SINGLE_DOT:
            if last:
                path.append("")
        else:
            path.append(segment)
    url.path = path
    hash_at = tail.find("#")
    query_part = tail if hash_at < 0 else tail[:hash_at]
    url.query = query_part.startswith("?")
    url.fragment = hash_at >= 0
    return url
