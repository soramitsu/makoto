#!/opt/homebrew/bin/python3.12
"""Differential corpus for tokio's `tls_names` (review F2), loopback-free.

usage: names_corpus.py [BINARY] [--seed N] [--cases M]

Three references:
- known answers: rustls-webpki 0.103.16's own PRESENTED_MATCHES_REFERENCE table,
  parsed from the local cargo registry (the version niue-core, the FI backend
  and kyc-vault lock);
- a Python port of webpki's `is_valid_dns_id` / `presented_id_matches_reference_id`
  for random names, and the platform's inet_pton for IP literals;
- certificates made with the openssl CLI in a scratch directory, whose subject
  alternative names are read back with `openssl x509 -ext subjectAltName` (an
  independent DER parser), plus truncated and mutated DER against a Python
  walker that follows the same refusal rules.

Exit 0 when every record agrees and the harness exits 0.
"""
import ast
import os
import random
import re
import socket
import struct
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
BINARY = os.path.join(HERE, "names", "target", "debug", "tokio_names_conformance")
WEBPKI = os.path.expanduser(
    "~/.cargo/registry/src/index.crates.io-1949cf8c6b5b557f/rustls-webpki-0.103.16/src/subject_name/dns_name.rs")
OPENSSL = "/opt/homebrew/bin/openssl"

NAME_OK, E_NO_SAN, E_NAME_MISMATCH, E_CERT_MALFORMED, E_SAN_DUPLICATE, E_BAD_REFERENCE = 0, -1, -2, -3, -4, -5


# --- Python port of webpki (rustls-webpki 0.103.16, subject_name/dns_name.rs) ---

def valid_dns_id(name, presented):
    if len(name) > 253:
        return False
    i = 0
    dot_count = 0
    label_length = 0
    numeric = False
    hyphen_end = False
    wild = presented and name[:1] == b"*"
    if wild:
        if name[:2] != b"*.":
            return False
        i = 2
        dot_count = 1
    if i >= len(name):
        return False
    while i < len(name):
        c = name[i]
        if c == 0x2D:
            if label_length == 0:
                return False
            numeric, hyphen_end = False, True
            label_length += 1
            if label_length > 63:
                return False
        elif 0x30 <= c <= 0x39:
            if label_length == 0:
                numeric = True
            hyphen_end = False
            label_length += 1
            if label_length > 63:
                return False
        elif 0x41 <= c <= 0x5A or 0x61 <= c <= 0x7A or c == 0x5F:
            numeric, hyphen_end = False, False
            label_length += 1
            if label_length > 63:
                return False
        elif c == 0x2E:
            dot_count += 1
            if label_length == 0 or hyphen_end:
                return False
            label_length = 0
        else:
            return False
        i += 1
    if label_length == 0 and presented:
        return False
    if hyphen_end or numeric:
        return False
    if wild:
        count = dot_count if label_length == 0 else dot_count + 1
        if count < 3:
            return False
    return True


def lower(b):
    return b + 32 if 0x41 <= b <= 0x5A else b


def matches(presented, reference):
    """True only for webpki's Ok(true); Ok(false) and Err are both 'no match'."""
    if not valid_dns_id(presented, True) or not valid_dns_id(reference, False):
        return False
    p, r = 0, 0
    if presented[:1] == b"*":
        p = 1
        while True:
            if r >= len(reference):
                return False
            r += 1
            if r < len(reference) and reference[r] == 0x2E:
                break
    while True:
        if p >= len(presented) or r >= len(reference) or lower(presented[p]) != lower(reference[r]):
            return False
        pb = presented[p]
        p += 1
        r += 1
        if p == len(presented):
            if pb == 0x2E:
                return False
            break
    if r < len(reference):
        if reference[r] != 0x2E:
            return False
        r += 1
        if r < len(reference):
            return False
    return True


def webpki_table():
    """(presented, reference, matched) from webpki's own test table."""
    src = open(WEBPKI).read()
    start = src.index("const PRESENTED_MATCHES_REFERENCE")
    end = src.index("];", start)
    # Drop line comments: the table keeps a few entries commented out.
    body = "\n".join(line.split("//", 1)[0] for line in src[start:end].splitlines())
    out = []
    for m in re.finditer(r'\(\s*(b"(?:[^"\\]|\\.)*")\s*,\s*(b"(?:[^"\\]|\\.)*")\s*,\s*(Ok\((?:true|false)\)|Err\([^)]*\))\s*,?\s*\)', body):
        p = ast.literal_eval(m.group(1))
        r = ast.literal_eval(m.group(2))
        out.append((p, r, m.group(3) == "Ok(true)"))
    return out


# --- host kinds ---

def inet(family, s):
    try:
        socket.inet_pton(family, s.decode("latin-1"))
        return b"\0" not in s
    except (OSError, UnicodeDecodeError, ValueError):
        return False


def strict_ipv4(s):
    parts = s.split(b".")
    if len(parts) != 4:
        return False
    for p in parts:
        if not (1 <= len(p) <= 3) or not p.isdigit() or (len(p) > 1 and p[:1] == b"0") or int(p) > 255:
            return False
    return True


def strict_ipv6(s):
    """RFC 4291 text form: 1 to 4 hex digits per group, at most one `::` standing
    for at least one group, a strict dotted quad only as the final part."""
    if s.count(b"::") > 1 or b":::" in s:
        return False
    gap = b"::" in s
    if gap:
        head, tail = s.split(b"::")
        groups = (head.split(b":") if head else []) + (tail.split(b":") if tail else [])
    else:
        groups = s.split(b":")
    final = s.rsplit(b":", 1)[-1]
    n = 0
    for i, g in enumerate(groups):
        if b"." in g:
            if i != len(groups) - 1 or g != final or not strict_ipv4(g):
                return False
            n += 2
        elif 1 <= len(g) <= 4 and all(c in b"0123456789abcdefABCDEF" for c in g):
            n += 1
        else:
            return False
    return n <= 7 if gap else n == 8


def expected_kind(s):
    if strict_ipv4(s):
        return 2
    if strict_ipv6(s):
        return 3
    if valid_dns_id(s, False):
        return 1
    return 0


# --- DER walker with the same refusal rules as tls_names.mkt ---

def tlv(d, at, end):
    if at >= end or end - at < 2:
        return None
    tag = d[at]
    if tag & 0x1F == 0x1F:
        return None
    first = d[at + 1]
    start = at + 2
    if first < 128:
        n = first
    elif first == 0x81:
        if end - start < 1 or d[start] < 128:
            return None
        n = d[start]
        start += 1
    elif first == 0x82:
        if end - start < 2 or d[start] == 0:
            return None
        n = d[start] * 256 + d[start + 1]
        start += 2
    else:
        return None
    if n > end - start:
        return None
    return tag, start, start + n


def verdict(der, reference, first_match=False):
    """tls_names' verdict; `first_match` stops at the first matching dNSName
    as rustls-webpki's `verify_dns_names` does (its `find_map`)."""
    if not valid_dns_id(reference, False):
        return E_BAD_REFERENCE
    t = tlv(der, 0, len(der))
    if not t or t[0] != 0x30 or t[2] != len(der):
        return E_CERT_MALFORMED
    t = tlv(der, t[1], t[2])
    if not t or t[0] != 0x30:
        return E_CERT_MALFORMED
    p, te = t[1], t[2]
    ext = None
    while p < te:
        t = tlv(der, p, te)
        if not t:
            return E_CERT_MALFORMED
        if t[0] == 0xA3:
            if ext:
                return E_CERT_MALFORMED
            ext = (t[1], t[2])
        p = t[2]
    if not ext:
        return E_NO_SAN
    t = tlv(der, ext[0], ext[1])
    if not t or t[0] != 0x30 or t[2] != ext[1]:
        return E_CERT_MALFORMED
    q, xe = t[1], t[2]
    san = None
    while q < xe:
        t = tlv(der, q, xe)
        if not t or t[0] != 0x30:
            return E_CERT_MALFORMED
        a, z = t[1], t[2]
        q = z
        o = tlv(der, a, z)
        if not o or o[0] != 0x06:
            return E_CERT_MALFORMED
        if der[o[1]:o[2]] == b"\x55\x1d\x11":
            v = tlv(der, o[2], z)
            if not v:
                return E_CERT_MALFORMED
            if v[0] == 0x01:
                v = tlv(der, v[2], z)
                if not v:
                    return E_CERT_MALFORMED
            if v[0] != 0x04 or v[2] != z:
                return E_CERT_MALFORMED
            if san:
                return E_SAN_DUPLICATE
            san = (v[1], v[2])
    if not san:
        return E_NO_SAN
    t = tlv(der, san[0], san[1])
    if not t or t[0] != 0x30 or t[2] != san[1]:
        return E_CERT_MALFORMED
    g, ge = t[1], t[2]
    matched = False
    while g < ge:
        t = tlv(der, g, ge)
        if not t:
            return E_CERT_MALFORMED
        if t[0] == 0x82 and not matched:
            matched = matches(der[t[1]:t[2]], reference)
            if matched and first_match:
                return NAME_OK
        g = t[2]
    return NAME_OK if matched else E_NAME_MISMATCH


# --- harness ---

def rec(op, a, b=b""):
    assert len(a) <= 16384 and len(b) <= 16384
    return bytes([op]) + struct.pack("<H", len(a)) + a + struct.pack("<H", len(b)) + b


def run(cases):
    payload = b"".join(rec(op, a, b) for op, a, b, _, _ in cases)
    proc = subprocess.run([BINARY], input=payload, capture_output=True, timeout=600)
    lines = proc.stdout.decode("latin-1").split("\n")
    if lines and lines[-1] == "":
        lines.pop()
    return lines, proc.returncode


def openssl_certs(work):
    """(label, der, san_dns_names or None) for certificates made with openssl."""
    specs = [
        ("cn-only", "localhost", None),
        ("dns-localhost", "x", "DNS:localhost"),
        ("ip-only", "127.0.0.1", "IP:127.0.0.1,IP:::1"),
        ("wild", "w", "DNS:*.example.test"),
        ("partial", "p", "DNS:f*.example.test"),
        ("upper", "u", "DNS:WWW.Example.TEST"),
        ("email-and-dns", "e", "email:a@example.test,DNS:mail.example.test"),
        ("critical", "c", "critical,DNS:crit.example.test"),
        ("uri-and-dns", "r", "URI:https://example.test/,DNS:uri.example.test"),
        ("underscore", "s", "DNS:_srv.example.test"),
        ("wild-short", "ws", "DNS:*.test"),
        ("trailing-dot", "td", "DNS:example.test."),
        ("many", "m", ",".join(f"DNS:host{i}.example.test" for i in range(150)) + ",DNS:last.example.test"),
        # Owner decision (a): made well formed here, then the second entry's
        # length is overstated in place (see `overstate_last_dns`).
        ("match-then-more", "mm", "DNS:localhost,DNS:abcd"),
        ("more-then-match", "mt", "DNS:abcd,DNS:localhost"),
    ]
    out = []
    for label, cn, san in specs:
        key = os.path.join(work, label + ".key")
        der = os.path.join(work, label + ".der")
        cmd = [OPENSSL, "req", "-x509", "-newkey", "ec", "-pkeyopt", "ec_paramgen_curve:P-256", "-nodes",
               "-keyout", key, "-outform", "DER", "-out", der, "-days", "1", "-subj", "/CN=" + cn]
        if san:
            cmd += ["-addext", "subjectAltName=" + san]
        subprocess.run(cmd, check=True, capture_output=True)
        text = subprocess.run([OPENSSL, "x509", "-inform", "DER", "-in", der, "-noout", "-ext", "subjectAltName"],
                              capture_output=True, text=True).stdout
        names = None
        if "Subject Alternative Name" in text:
            body = text.split("\n", 1)[1]
            names = [x.strip()[4:].encode() for x in body.split(",") if x.strip().startswith("DNS:")]
        out.append((label, open(der, "rb").read(), names))
    return out


def overstate_dns(der, name):
    """`der` with the length byte of the dNSName entry `name` raised by one, in
    place: every enclosing length stays right, and the entry now runs past the
    end of the GeneralNames SEQUENCE (a malformed GeneralName)."""
    entry = b"\x82" + bytes([len(name)]) + name
    assert der.count(entry) == 1
    at = der.index(entry)
    return der[:at + 1] + bytes([len(name) + 1]) + der[at + 2:]


def duplicate_san(der):
    """Append a second SAN extension inside the extensions SEQUENCE (DER lengths fixed up)."""
    second = bytes.fromhex("300f0603551d1104083006820461626364")  # DNS:abcd
    def enc_len(n):
        if n < 128:
            return bytes([n])
        if n < 256:
            return bytes([0x81, n])
        return bytes([0x82, n >> 8, n & 255])

    def walk(d, at):
        t = tlv(d, at, len(d))
        return t

    c = walk(der, 0)
    tbs = tlv(der, c[1], c[2])
    p = tbs[1]
    while p < tbs[2]:
        t = tlv(der, p, tbs[2])
        if t[0] == 0xA3:
            seq = tlv(der, t[1], t[2])
            exts = der[seq[1]:seq[2]] + second
            new_seq = b"\x30" + enc_len(len(exts)) + exts
            new_a3 = b"\xa3" + enc_len(len(new_seq)) + new_seq
            tbs_body = der[tbs[1]:p] + new_a3 + der[t[2]:tbs[2]]
            new_tbs = b"\x30" + enc_len(len(tbs_body)) + tbs_body
            cert_body = new_tbs + der[tbs[2]:c[2]]
            return b"\x30" + enc_len(len(cert_body)) + cert_body
        p = t[2]
    raise ValueError("no extensions")


def main():
    args = sys.argv[1:]
    global BINARY
    seed, count = 1, 20000
    while args:
        a = args.pop(0)
        if a == "--seed":
            seed = int(args.pop(0))
        elif a == "--cases":
            count = int(args.pop(0))
        else:
            BINARY = a
    rng = random.Random(seed)
    cases = []  # (op, a, b, expected, label)

    table = webpki_table()
    for p, r, m in table:
        cases.append((1, p, r, "1" if m else "0", "webpki table"))
        # The Python port must agree with webpki's table too (checks the port).
        assert matches(p, r) == m, (p, r, m)

    hand = [(b"f*.example.test", b"foo.example.test", False), (b"*.example.test", b"a.example.test", True),
            (b"*.example.test", b"a.b.example.test", False), (b"*.example.test", b"example.test", False),
            (b"localhost", b"LOCALHOST", True), (b"localhost", b"localhost.", True),
            (b"localhost.", b"localhost", False), (b"a" * 63 + b".test", b"a" * 63 + b".test", True),
            (b"a" * 64 + b".test", b"a" * 64 + b".test", False), (b"*.a.b", b".a.b", False),
            (b"*.a.b", b"*.a.b", False), (b"127.0.0.1", b"127.0.0.1", False), (b"a-.b", b"a-.b", False),
            (b"-a.b", b"-a.b", False), (b"a_b.c", b"A_B.C", True), (b"*.*.a.b", b"x.y.a.b", False)]
    for p, r, m in hand:
        cases.append((1, p, r, "1" if m else "0", "hand"))

    alphabet = b"aAbz09-_.*:x"
    for _ in range(count):
        p = bytes(rng.choice(alphabet) for _ in range(rng.randint(0, 10)))
        r = bytes(rng.choice(alphabet) for _ in range(rng.randint(0, 10)))
        if rng.random() < 0.3:
            r = p.replace(b"*", bytes([rng.choice(b"abc")]) * rng.randint(1, 3))
        cases.append((1, p, r, "1" if matches(p, r) else "0", "random"))

    hosts = [b"", b"localhost", b"127.0.0.1", b"0.0.0.0", b"255.255.255.255", b"256.0.0.1", b"01.2.3.4",
             b"1.2.3", b"1.2.3.4.5", b"127.1", b"::1", b"::", b":::", b"1::", b"::ffff:127.0.0.1",
             b"1:2:3:4:5:6:7:8", b"1:2:3:4:5:6:7:8:9", b"1:2:3:4:5:6:7::", b"1:2:3:4:5:6:7::8",
             b"fe80::1%en0", b"[::1]", b"12345::", b"1:2:3:4:5:6:1.2.3.4", b"1:2:3:4:5:6:7:1.2.3.4",
             b"::1.2.3.4", b"::01.2.3.4", b"a.b", b"a..b", b"localhost.", b"x" * 254, b"1.2.3.a",
             b"ABCD::EF", b"abcde::1", b":1", b"1:", b"1::2::3"]
    for h in hosts:
        cases.append((2, h, b"", str(expected_kind(h)), "host table"))
    halpha = b"0123456789.:abcdefABCDEFgx%"
    for _ in range(count):
        h = bytes(rng.choice(halpha) for _ in range(rng.randint(0, 20)))
        if rng.random() < 0.3:
            h = ".".join(str(rng.choice([0, 1, 9, 10, 99, 100, 199, 255, 256, 999])) for _ in range(rng.randint(3, 5))).encode()
        cases.append((2, h, b"", str(expected_kind(h)), "host random"))


    with tempfile.TemporaryDirectory(dir=os.path.join(HERE, "..", "target")) as work:
        certs = openssl_certs(work)
    refs = [b"localhost", b"LOCALHOST", b"foo.example.test", b"a.example.test", b"a.b.example.test",
            b"www.example.test", b"mail.example.test", b"crit.example.test", b"uri.example.test",
            b"_srv.example.test", b"x.test", b"example.test", b"example.test.", b"host7.example.test",
            b"last.example.test", b"127.0.0.1", b"", b"abcd", b"localhost."]
    for label, der, names in certs:
        for r in refs:
            if not valid_dns_id(r, False):
                want = E_BAD_REFERENCE
            elif names is None:
                want = E_NO_SAN
            else:
                want = NAME_OK if any(matches(n, r) for n in names) else E_NAME_MISMATCH
            # The walker must agree with openssl's own reading of the SAN.
            assert verdict(der, r) == want, (label, r, verdict(der, r), want)
            cases.append((3, der, r, str(want), "openssl " + label))
        dup = duplicate_san(der) if names is not None else None
        if dup:
            cases.append((3, dup, b"localhost", str(verdict(dup, b"localhost")), "duplicate SAN " + label))
            assert verdict(dup, b"localhost") == E_SAN_DUPLICATE
        for cut in range(0, len(der), max(1, len(der) // 64)):
            cases.append((3, der[:cut], b"localhost", str(verdict(der[:cut], b"localhost")), "truncated"))
        for _ in range(count // 50):
            m = bytearray(der)
            for _ in range(rng.randint(1, 4)):
                m[rng.randrange(len(m))] = rng.randrange(256)
            r = rng.choice(refs)
            cases.append((3, bytes(m), r, str(verdict(bytes(m), r)), "mutated"))

    # Owner decision (a): a malformed GeneralName after a matching dNSName.
    # tls_names walks the whole SAN and refuses (E_CERT_MALFORMED); webpki
    # stops at the first match and accepts. Before the match both refuse.
    named = {}
    for label, der, names in certs:
        if label == "match-then-more":
            bad_after = overstate_dns(der, b"abcd")
            assert verdict(bad_after, b"localhost") == E_CERT_MALFORMED
            assert verdict(bad_after, b"localhost", first_match=True) == NAME_OK
            named["a after"] = (len(cases), verdict(bad_after, b"localhost", first_match=True))
            cases.append((3, bad_after, b"localhost", str(E_CERT_MALFORMED), "decision-a malformed after match"))
        if label == "more-then-match":
            bad_before = overstate_dns(der, b"abcd")
            assert verdict(bad_before, b"localhost") == E_CERT_MALFORMED
            assert verdict(bad_before, b"localhost", first_match=True) == E_CERT_MALFORMED
            named["a before"] = (len(cases), verdict(bad_before, b"localhost", first_match=True))
            cases.append((3, bad_before, b"localhost", str(E_CERT_MALFORMED), "decision-a malformed before match"))
        if label == "dns-localhost":
            # Point (b): a trailing-dot reference against DNS:localhost.
            assert matches(b"localhost", b"localhost.")
            named["b verdict"] = (len(cases), NAME_OK)
            cases.append((3, der, b"localhost.", str(NAME_OK), "trailing-dot-b leaf_dns_verdict"))
    named["b kind"] = (len(cases), 1)
    cases.append((2, b"localhost.", b"", "1", "trailing-dot-b host_kind"))

    lines, code = run(cases)
    for key, what in [("a after", "decision (a) DNS:localhost then a malformed GeneralName, reference localhost"),
                      ("a before", "decision (a) a malformed GeneralName then DNS:localhost, reference localhost"),
                      ("b kind", "point (b) host_kind(\"localhost.\")"),
                      ("b verdict", "point (b) leaf_dns_verdict(DNS:localhost leaf, \"localhost.\")")]:
        i, webpki = named[key]
        got = lines[i] if i < len(lines) else "<missing>"
        side = f"; webpki (first match) {webpki}" if key.startswith("a") or key == "b verdict" else ""
        print(f"{what}: tokio {got}{side}")
    agree = 0
    bad = []
    for i, (op, a, b, want, label) in enumerate(cases):
        got = lines[i] if i < len(lines) else "<missing>"
        if got == want:
            agree += 1
        else:
            bad.append((label, op, a[:80], b[:80], want, got))
    for x in bad[:20]:
        print("DISAGREE", x)
    # The host runtime treats `host` as an address exactly when inet_pton accepts
    # it. Unsafe: tokio says IP where the platform does not (the name would get
    # OpenSSL's DNS check only). Stricter: the platform accepts an address that
    # tokio refuses before the handshake (fails closed).
    unsafe, stricter, stricter_examples = 0, 0, []
    for i, (op, a, b, want, label) in enumerate(cases):
        if op != 2 or i >= len(lines):
            continue
        k = lines[i]
        v4, v6 = inet(socket.AF_INET, a), inet(socket.AF_INET6, a)
        if (k == "2" and not v4) or (k == "3" and not v6):
            unsafe += 1
        if k not in ("2", "3") and (v4 or v6):
            stricter += 1
            if len(stricter_examples) < 6:
                stricter_examples.append(a)
    by = {}
    for op, _, _, _, label in cases:
        k = label.split(" ")[0]
        by[k] = by.get(k, 0) + 1
    print(f"webpki table cases: {len(table)}; against this platform's inet_pton: unsafe={unsafe} "
          f"stricter={stricter} {stricter_examples}")
    print("records by source:", ", ".join(f"{k} {v}" for k, v in sorted(by.items())))
    print(f"{agree} agree, {len(bad)} disagree, harness exit {code}")
    return 0 if not bad and code == 0 and unsafe == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
