#!/usr/bin/env python3
"""Runs the REAL crates beside the two Python transcriptions.

Two binaries that were on this machine already contain the crates; nothing is
built. `kamotsu` (makoto/Cargo.lock) parses `Kamotsu.workspace.toml` with
toml 0.8.23 / toml_edit 0.22.27 / winnow 0.7.15 and prints the crate's Display;
`plan --workspace` reads and prints, it changes nothing. `iroha_admin`
(niue-fi-core, built 2026-12-11) loads its file with toml 1.1.8 / toml_parser
1.1.5 and prints Iroha's error chain, the crate's Display at its end.

For each document: 0.8.23 accepts or gives its text; 1.1.8 accepts or gives its
text; and for `a = VALUE` documents the 0.8.23 value, which serde's type error
repeats. A document that names `torii` or `extends` is never given to
`iroha_admin`: a complete file would make it open a connection.

One process at a time, at low priority.
"""

import argparse
import re
import subprocess
import sys
import tempfile
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
sys.dont_write_bytecode = True
sys.setrecursionlimit(60000)

import compare  # noqa: E402
import corpus  # noqa: E402

ADMIN = corpus.NIUE / "niue-fi-core/backend/target/debug/iroha_admin"
TYPED = re.compile(r"(unknown field|missing field|invalid type|invalid value|duplicate field)")
ESCAPES = {"n": "\n", "t": "\t", "r": "\r", "\\": "\\", '"': '"', "'": "'", "0": "\0"}


def unescape(text):
    return re.sub(r"\\(u\{([0-9a-f]+)\}|.)", lambda m: chr(int(m[2], 16)) if m[2] else ESCAPES[m[1]], text)


def run(command, where):
    done = subprocess.run(["/usr/bin/nice", "-n", "10", *command], cwd=where, env={}, stdin=subprocess.DEVNULL,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    return done.stdout.decode()


def real08(kamotsu, where, data):
    """("ok", note) or ("err", Display text)."""
    path = where / "Kamotsu.workspace.toml"
    path.write_bytes(data)
    out = run([str(kamotsu), "--package", str(where), "plan", "--workspace"], where)
    head = f"error[K0003]: invalid {path}: "
    if not out.startswith(head):
        return "ok", out
    text = out[len(head):]
    last = text.rstrip("\n").split("\n")
    for line in last:
        if TYPED.match(line):
            return "ok", text
    return "err", text


def real11(where, data):
    path = where / "c.toml"
    path.write_bytes(data)
    out = run([str(ADMIN), str(path), "list-domains"], where)
    head = 'Error: "invalid account client configuration: Failed to load configuration: '
    assert out.startswith(head) and out.endswith('"\n'), out[:300]
    text = unescape(out[len(head):-2])
    mark = "Error while deserializing file contents as TOML: "
    if text.startswith(mark):
        return "err", text[len(mark):]
    assert "missing parameter: `torii_url`" in text, text[:300]
    return "ok", text


def echoed(kind, value):
    """What serde's type error says of a value; None when it says too little."""
    if kind == "integer":
        return f"invalid type: integer `{value}`"
    if kind == "boolean":
        return f"invalid type: boolean `{str(value).lower()}`"
    if kind in ("table", "datetime"):
        return "invalid type: map"
    if kind == "float":
        return "invalid type: floating point `"
    return None


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--kamotsu", type=Path, required=True)
    parser.add_argument("--stride", type=int, default=1, help="take every n-th document")
    parser.add_argument("--random", type=int, default=0)
    parser.add_argument("--seed", type=int, default=118)
    parser.add_argument("--only", choices=("08", "11", "values"))
    parser.add_argument("--reports", action="store_true", help="only the documents written for the reports of 1.1.8")
    args = parser.parse_args()
    kamotsu = args.kamotsu.resolve(strict=True)
    m8, m11 = compare.load_models()
    texts = list(dict.fromkeys([*corpus.handwritten(), *corpus.cut_and_changed(), *corpus.generated(args.random, args.seed)]))[::args.stride]
    if args.reports:
        texts = list(dict.fromkeys(corpus.REPORTS))
    counts, wrong = Counter(), []
    with tempfile.TemporaryDirectory(dir=HERE.parent / "target") as name:
        where = Path(name)
        for i, text in enumerate(texts):
            if i % 500 == 0:
                print(f"  {i} of {len(texts)}, {len(wrong)} differ", file=sys.stderr, flush=True)
            data = text.encode()
            if args.only in (None, "08") and "workspace" not in text:
                want, got = m8.load(data), real08(kamotsu, where, data)
                want = ("err", want[2] if len(want) > 2 else want[1]) if want[0] == "err" else ("ok",)
                same = want[0] == got[0] and (want[0] == "ok" or want[1].rstrip("\n") == got[1].rstrip("\n"))
                counts["0.8.23 " + got[0]] += 1
                counts["0.8.23 texts compared"] += want[0] == got[0] == "err"
                if not same:
                    wrong.append(("0.8.23", text, want, got))
            if args.only in (None, "11") and "torii" not in text and "extends" not in text:
                want, got = m11.load(data), real11(where, data)
                same = want[0] == got[0] and (want[0] == "ok" or want[1] == got[1])
                counts["1.1.8 " + got[0]] += 1
                counts["1.1.8 texts compared"] += want[0] == got[0] == "err"
                if not same:
                    wrong.append(("1.1.8", text, want, got))
        if args.only in (None, "values"):
            values = [v for line in corpus.VALUES.split("\n") for v in line.split("|")] + corpus.STRINGS
            for v in values:
                want = m8.load(("a = " + v).encode())
                if want[0] != "ok" or list(want[1][1]) != ["a"]:
                    continue
                kind, value = want[1][1]["a"]
                if kind == "string":
                    document = f"[workspace]\nmembers = [{v}]\n"
                    note = "workspace member "
                else:
                    document, note = f"[workspace]\nmembers = {v}\n", echoed(kind, value)
                if note is None:
                    continue
                got = real08(kamotsu, where, document.encode())
                counts["0.8.23 value " + kind] += 1
                ok = got[0] == "ok" and note in got[1]
                if ok and kind == "string":
                    m = re.match(r'error\[K0003\]: (?:cannot open )?workspace member "((?:[^"\\]|\\.)*)"', got[1])
                    ok = m is not None and unescape(m[1]) == value
                if ok and kind == "float":
                    shown = re.search(r"floating point `([^`]*)`", got[1])[1]
                    ok = m8.float_bits(float(shown)) == m8.float_bits(value) or (value != value and shown == "NaN")
                if not ok:
                    wrong.append(("0.8.23 value", document, want[1][1]["a"], got))
    for version, text, want, got in wrong[:60]:
        print(f"  {version}: {text[:200]!r}\n    model {str(want)[:500]}\n    crate {str(got)[:500]}", file=sys.stderr)
    print("; ".join(f"{k}: {n}" for k, n in sorted(counts.items())))
    if wrong:
        raise SystemExit(f"{len(wrong)} answers of the real crates differ from the transcriptions: {dict(Counter(w[0] for w in wrong))}")
    print("every answer of the real crates agrees with the transcriptions")


if __name__ == "__main__":
    main()
