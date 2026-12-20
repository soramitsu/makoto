#!/usr/bin/env python3.12
"""Differential check of libraries/ipaddr against Python's ipaddress module.

Builds nothing: run `kamotsu --package libraries/ipaddr/conformance build` first.
Usage: compare.py [--binary PATH] [--quick] [--interpreter]

Each input text is fed to the Makoto harness (records `[len][bytes]`) and to the
reference below; every output field must agree. Deliberate differences from the
Python reference, applied in `reference()` and listed in NOTES.md:
  * a zone id (`fe80::1%eth0`) is accepted by Python, refused by Rust and by ipaddr;
  * `is_private` and friends are the Rust std definitions, computed from explicit
    networks (Python's `is_private` is a different, wider set);
  * `SocketAddr::from_str` has no Python counterpart: the reference composes
    `ipaddress` with the Rust std grammar for ports and scope ids.
"""
import argparse
import ipaddress
import itertools
import os
import random
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
DEFAULT_BINARY = os.path.join(HERE, "target", "debug", "ipaddr_vectors")

V4_LOOP = ipaddress.ip_network("127.0.0.0/8")
V4_PRIVATE = [ipaddress.ip_network(n) for n in ("10.0.0.0/8", "172.16.0.0/12", "192.168.0.0/16")]
V4_LINK = ipaddress.ip_network("169.254.0.0/16")
V6_LINK = ipaddress.ip_network("fe80::/10")
V6_ULA = ipaddress.ip_network("fc00::/7")
MASK64 = (1 << 64) - 1


def parse_v4(s):
    try:
        return ipaddress.IPv4Address(s)
    except ValueError:
        return None


def parse_v6(s):
    if "%" in s:  # zone ids: deliberate difference (Rust refuses them)
        return None
    try:
        return ipaddress.IPv6Address(s)
    except ValueError:
        return None


def fields(a):
    if a is None:
        return (0, 0, 0)
    if a.version == 4:
        return (4, 0, int(a))
    return (6, int(a) >> 64, int(a) & MASK64)


def ip_text(a):
    return "%d %d %d" % fields(a)


def digits_value(s, limit):
    if not s or not all("0" <= c <= "9" for c in s):
        return None
    v = int(s)
    return v if v <= limit else None


def socket(s):
    """`SocketAddr::from_str` per Rust std (core/src/net/parser.rs)."""
    if s.startswith("["):
        close = s.find("]")
        if close < 0:
            return None
        inside, rest = s[1:close], s[close + 1:]
        scope = 0
        if "%" in inside:
            inside, sc = inside.split("%", 1)
            scope = digits_value(sc, 4294967295)
            if scope is None:
                return None
        a = parse_v6(inside)
        if a is None or not rest.startswith(":"):
            return None
        port = digits_value(rest[1:], 65535)
        if port is None:
            return None
        return (6, int(a) >> 64, int(a) & MASK64, port, scope)
    if ":" not in s:
        return None
    host, port_text = s.split(":", 1)
    a = parse_v4(host)
    port = digits_value(port_text, 65535)
    if a is None or port is None:
        return None
    return (4, 0, int(a), port, 0)


def reference(raw):
    s = raw.decode("latin-1")
    v4 = parse_v4(s)
    v6 = parse_v6(s)
    a = v4 if v4 is not None else v6
    out = ["P " + ip_text(a)]
    out.append("V4 %d" % (4 if v4 is not None else 0))
    out.append("V6 %d" % (6 if v6 is not None else 0))
    canon = a if (a is not None and str(a) == s) else None
    out.append("C " + ip_text(canon))
    text = str(a).encode() if a is not None else b""
    out.append("F " + "".join("%d," % b for b in text))
    if a is None:
        flags = "00000"
    elif a.version == 4:
        flags = "%d%d%d%d0" % (a in V4_LOOP, int(a) == 0, any(a in n for n in V4_PRIVATE), a in V4_LINK)
    else:
        flags = "%d%d0%d%d" % (int(a) == 1, int(a) == 0, a in V6_LINK, a in V6_ULA)
    out.append("L " + flags)
    mapped = a.ipv4_mapped if (a is not None and a.version == 6) else None
    out.append("M " + ip_text(mapped))
    out.append("K " + ip_text(mapped if mapped is not None else a))
    sk = socket(s)
    out.append("S " + ("%d %d %d %d %d" % sk if sk else "0 0 0 0 0"))
    return " ".join(out)


# ----------------------------------------------------------------------------------
# Corpus
# ----------------------------------------------------------------------------------

RUST_VECTORS = [
    # core/tests/net/parser.rs and ip_addr.rs (accepted and refused)
    "127.0.0.1", "255.255.255.255", "0.0.0.0", "256.0.0.1", "255.0.0", "255.0.0.1.2", "255.0..1",
    "127.0.0.1:123", "127.0.0.01", "0127.0.0.1", "1.2.3.4.", "1..2.3", "", ".", "1.2.3.4/8",
    "0:0:0:0:0:0:0:0", "1:02:003:0004:0005:0006:0007:0008", "0:0:0:0:0:0:0:1", "::1", "::",
    "2a02:6b8::11:11", "::ffff:192.0.2.128", "::192.0.2.128", "1:2:3:4:5:6:7:8:9", "1:2:3:4:5:6:7",
    "1:2:3:4:5:6:7:8:", ":1:2:3:4:5:6:7:8", "1:2:3:4:5:6:1.2.3.4", "1:2:3:4:5:1.2.3.4",
    "1:2:3:4:5:6:7:1.2.3.4", "::1.2.3.4", "::1.2.3.04", "::01.2.3.4", "1::2::3", "1:::2", ":::",
    "1:2:3:4::", "::1:2:3:4:5:6:7", "1:2:3:4:5:6:7::", "::1:2:3:4:5:6:7:8", "1:2:3:4:5:6:7:8::",
    "1::2:3:4:5:6:7:8", "1.2.3.4::", "fe80::1%eth0", "fe80::1%1", "::12345", "::0x1", "::ABCD",
    "FE80::1", "1:2:3:4:5:6:1.2.3.04", "[::1]:8080", "[::1%3]:80", "[::1%]:80", "[::1]", "[::1]:",
    "1.2.3.4:0", "1.2.3.4:65535", "1.2.3.4:65536", "1.2.3.4:00080", "1.2.3.4:+80", "1.2.3.4:",
    "[::ffff:1.2.3.4]:443", "[1::2:]:80", "[1:2::3:4x]:80", "localhost:80", "0.0.0.0:3000",
    "[::]:0", "[::1%4294967295]:1", "[::1%4294967296]:1", "1.2.3.4:000000000000000000080",
    "10.1.2.3", "172.16.0.1", "172.31.255.255", "172.32.0.0", "192.168.0.1", "169.254.1.1",
    "fe80::", "febf::1", "fec0::1", "fc00::1", "fdff::1", "fe00::1", "::ffff:127.0.0.1",
    "::ffff:0:0", "::ffff:0.0.0.0", "::ffff:ffff:ffff", "64:ff9b::1.2.3.4", "2001:db8::1",
    "2001:DB8::1", "2001:db8:0:0:1:0:0:1", "2001:db8::1:0:0:1", "2001:0db8::1", "1:0:0:1:0:0:0:1",
    "0:0:1:0:0:1:0:0", "1:0:1:0:1:0:1:0", " 1.2.3.4", "1.2.3.4 ", "127.0.0.1,::1",
]

OCTETS = ["0", "1", "9", "10", "99", "100", "199", "200", "249", "250", "255", "256", "300",
          "999", "1000", "00", "01", "001", "010", "0255", "", "-1", "+1", "a", "0x1", " 1", "1 ",
          "\xb2"]
GROUP_VALUES = [0, 1, 0xffff, 0x1234, 0xabcd, 0x10, 0xf00, 0x7f]
ALPHABET = "0123456789abcdefABCDEF:.%[]x -/g"


def v6_spellings(groups, rng):
    a = ipaddress.IPv6Address(int("".join("%04x" % g for g in groups), 16))
    canon = str(a)
    out = [canon, a.exploded, ":".join("%x" % g for g in groups), canon.upper()]
    if rng.random() < 0.3:
        out.append(":".join("%04X" % g for g in groups))
        # compress a run other than the canonical one, when there is one
        for start in range(8):
            for end in range(start + 1, 9):
                if all(g == 0 for g in groups[start:end]):
                    head = ":".join("%x" % g for g in groups[:start])
                    tail = ":".join("%x" % g for g in groups[end:])
                    out.append(head + "::" + tail)
        v4 = ipaddress.IPv4Address(((groups[6] << 16) | groups[7]))
        out.append(":".join("%x" % g for g in groups[:6]) + ":" + str(v4))
        out.append("[" + canon + "]")
        out.append(canon + "%1")
    return out


def corpus(quick, rng):
    seen = set()
    items = []

    def add(s):
        b = s.encode("latin-1") if isinstance(s, str) else s
        if len(b) <= 255 and b not in seen:
            seen.add(b)
            items.append(b)

    for s in RUST_VECTORS:
        add(s)
    octets = OCTETS if not quick else OCTETS[:12]
    for parts in itertools.product(octets, repeat=4):
        add(".".join(parts))
    for parts in itertools.product(octets, repeat=3):
        add(".".join(parts))
    for _ in range(2000 if quick else 20000):
        add(".".join(rng.choice(OCTETS) for _ in range(5)))
    n6 = 2000 if quick else 60000
    for _ in range(n6):
        groups = [rng.choice(GROUP_VALUES) for _ in range(8)]
        for s in v6_spellings(groups, rng):
            add(s)
    # every mapped address over a few octets, plus IPv4-compatible forms
    for o in itertools.product(["0", "1", "127", "255"], repeat=4):
        v4 = ".".join(o)
        add("::ffff:" + v4)
        add("::" + v4)
        add("::FFFF:" + v4)
        add("0:0:0:0:0:ffff:" + v4)
    # sockets
    hosts = ["1.2.3.4", "0.0.0.0", "127.0.0.1", "255.255.255.255", "[::1]", "[::]", "[fe80::1%2]",
             "[::ffff:1.2.3.4]", "[2001:db8::1]", "[::1%]", "[1.2.3.4]", "::1", "[::1"]
    ports = ["", "0", "80", "080", "65535", "65536", "99999", "+1", "-1", "8a", "000000000000443",
             "4294967296"]
    for h in hosts:
        add(h)
        for p in ports:
            add(h + ":" + p)
    # one-byte changes of valid texts
    seeds = [s for s in items if (parse_v4(s.decode("latin-1")) or parse_v6(s.decode("latin-1")))]
    rng.shuffle(seeds)
    seeds = seeds[:200 if quick else 1500]
    seeds += [b"[::1]:80", b"1.2.3.4:80", b"[fe80::1%7]:443"]
    for s in seeds:
        t = s.decode("latin-1")
        for i in range(len(t) + 1):
            for c in ALPHABET:
                add(t[:i] + c + t[i:])
                if i < len(t):
                    add(t[:i] + c + t[i + 1:])
            if i < len(t):
                add(t[:i] + t[i + 1:])
    for _ in range(5000 if quick else 100000):
        n = rng.randrange(0, 48)
        add("".join(rng.choice(ALPHABET) for _ in range(n)))
    for _ in range(200 if quick else 2000):
        add(bytes(rng.randrange(256) for _ in range(rng.randrange(0, 50))))
    return items


def run_binary(binary, batch):
    stdin = b"".join(bytes([len(b)]) + b for b in batch)
    proc = subprocess.run([binary], input=stdin, capture_output=True, check=False)
    lines = proc.stdout.decode("latin-1").split("\n")
    if lines and lines[-1] == "":
        lines.pop()
    return proc.returncode, lines


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--binary", default=DEFAULT_BINARY)
    ap.add_argument("--quick", action="store_true")
    ap.add_argument("--seed", type=int, default=20261218)
    ap.add_argument("--show", type=int, default=10)
    args = ap.parse_args()
    rng = random.Random(args.seed)
    items = corpus(args.quick, rng)
    mismatches = 0
    shown = 0
    accepted = 0
    batch_size = 50000
    for start in range(0, len(items), batch_size):
        batch = items[start:start + batch_size]
        code, lines = run_binary(args.binary, batch)
        if code != 0 or len(lines) != len(batch):
            print("harness failed: exit %d, %d lines for %d records" % (code, len(lines), len(batch)))
            return 2
        for raw, got in zip(batch, lines):
            want = reference(raw)
            if not want.startswith("P 0 "):
                accepted += 1
            if got != want:
                mismatches += 1
                if shown < args.show:
                    shown += 1
                    print("MISMATCH %r\n  makoto: %s\n  python: %s" % (raw, got, want))
    print("ipaddr: %d inputs (%d parse as an address), %d mismatches" % (len(items), accepted, mismatches))
    return 1 if mismatches else 0


if __name__ == "__main__":
    sys.exit(main())
