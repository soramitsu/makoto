#!/opt/homebrew/bin/python3.12
"""Check memchr's conformance vectors without cargo (review F5 lane).

memchr/conformance/compare.py compares the 256 rows of `search_vectors` with Rust
memchr 2.8.3 and needs an offline cargo build, which this lane may not run. This
script computes the same rows with Python's bytes.find / bytes.rfind and byte
scans (the semantics memchr's contracts state: first/last offset, overlapping
matches, None as 0 and Some(k) as k + 1) and compares them with the checked
native binary and, given --kamotsu, with the interpreter (`kamotsu run`).

  python3.12 vectors_oracle.py [--kamotsu PATH]
Exit status 0 when every row agrees.
"""
import argparse
import os
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
CONF = os.path.join(HERE, "..", "..", "..", "memchr", "conformance")
DATA = bytes([0, 97, 98, 99, 97, 98, 97, 98, 97, 255, 97, 98, 97, 99, 97, 98, 97, 0, 97, 97, 97, 98, 97, 98, 97,
              255])


def first(pred):
    for i, b in enumerate(DATA):
        if pred(b):
            return i + 1
    return 0


def last(pred):
    for i in range(len(DATA) - 1, -1, -1):
        if pred(DATA[i]):
            return i + 1
    return 0


def rows():
    out = []
    for seed in range(256):
        a, b, c = seed, (seed + 1) % 256, (seed - 1) % 256
        needle = bytes([97, 98, a, 98])
        if seed + 4 <= len(DATA):
            needle = DATA[seed:seed + 4]
        f = DATA.find(needle)
        r = DATA.rfind(needle)
        vals = [first(lambda x: x == a), last(lambda x: x == a),
                first(lambda x: x in (a, b)), last(lambda x: x in (a, b)),
                first(lambda x: x in (a, b, c)), last(lambda x: x in (a, b, c)),
                f + 1 if f >= 0 else 0, r + 1 if r >= 0 else 0]
        out.append(" ".join(str(v) for v in vals))
    return out


def compare(label, lines, want):
    if len(lines) != len(want):
        print(f"{label}: {len(lines)} rows, expected {len(want)}")
        return False
    bad = [i for i, (x, y) in enumerate(zip(lines, want)) if x != y]
    for i in bad[:5]:
        print(f"{label} row {i}: got {lines[i]!r} expected {want[i]!r}")
    print(f"{label}: {len(lines) - len(bad)} of {len(lines)} rows agree with the Python oracle")
    return not bad


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--kamotsu")
    args = ap.parse_args()
    want = rows()
    ok = True
    native = subprocess.run([os.path.join(CONF, "target", "debug", "search_vectors")], capture_output=True, text=True)
    ok &= native.returncode == 0 and compare("checked native", native.stdout.splitlines(), want)
    if args.kamotsu:
        env = dict(os.environ, XDG_CACHE_HOME=os.path.join(CONF, "target", "xdg-cache"))
        interp = subprocess.run([args.kamotsu, "run"], cwd=CONF, capture_output=True, text=True, env=env)
        lines = [x for x in interp.stdout.splitlines() if x and x[0].isdigit()]
        ok &= interp.returncode == 0 and compare("interpreter", lines, want)
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
