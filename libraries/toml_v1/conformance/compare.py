#!/usr/bin/env python3
"""Compares toml_v1 with two Python transcriptions of the Rust crates.

The oracle. `crate08_model.py` transcribes toml 0.8.23 (toml_edit 0.22.27 on
winnow 0.7.15) and `crate11_model.py` toml 1.1.8 (toml_parser 1.1.5), both
written from the crate sources and checked against the real crates by
`crates.py`. This script runs neither crate: agreement here is agreement with
the transcriptions. Python's own `tomllib` (TOML 1.0) is a second opinion on acceptance; the documents on which
it and the 0.8.23 transcription differ are counted by reason, and one without
a known reason fails the run.

For every document the native driver prints both parses (the tree or the whole
error text), the residual class and the value at a path; all of them are compared. Then the references are broken
on purpose, one rule at a time, and each break must be reported.

Run (one kamotsu process at a time):
  nice -n 10 python3.12 -I conformance/compare.py --kamotsu $K
"""

import argparse
import math
import re
import subprocess
import sys
import tomllib
import types
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
sys.dont_write_bytecode = True
sys.setrecursionlimit(60000)

import corpus  # noqa: E402

PATH = "a.b"
MARKER = "$__toml_private_datetime"


def load_models(changes=()):
    """Both transcriptions, freshly executed, with the text changes applied."""
    out = []
    saved = sys.modules.get("crate08_model")
    for name in ("crate08_model", "crate11_model"):
        source = (HERE / (name + ".py")).read_text()
        for where, old, new in changes:
            if where == name:
                assert source.count(old) >= 1, f"mutation does not apply: {old!r}"
                source = source.replace(old, new, 1)
        module = types.ModuleType(name)
        exec(compile(source, name + ".py", "exec"), module.__dict__)
        if name == "crate08_model":
            sys.modules[name] = module
        out.append(module)
    if saved is not None:
        sys.modules["crate08_model"] = saved
    return out


def plain(node, m8):
    """A model tree in comparable form."""
    kind, v = node
    if kind == "table":
        return ("table", {k: plain(x, m8) for k, x in v.items()})
    if kind == "array":
        return ("array", [plain(x, m8) for x in v])
    if kind == "float":
        return ("float", "nan" if math.isnan(v) else m8.float_bits(v))
    return (kind, v)


class Dump:
    """Reads the driver's dump back."""

    def __init__(self, text, m8, m11, first):
        self.text, self.at = text, 0
        self.m8, self.m11, self.first = m8, m11, first

    def until(self, stops):
        start = self.at
        while self.at < len(self.text) and self.text[self.at] not in stops:
            self.at += 1
        return self.text[start:self.at]

    def node(self):
        c = self.text[self.at]
        self.at += 1
        if c == "{":
            out = {}
            while self.text[self.at] != "}":
                name = bytes.fromhex(self.until(":")).decode()
                self.at += 1
                assert name not in out, "key twice in a dump"
                out[name] = self.node()
                assert self.text[self.at] == ","
                self.at += 1
            self.at += 1
            return ("table", out)
        if c == "[":
            out = []
            while self.text[self.at] != "]":
                out.append(self.node())
                assert self.text[self.at] == ","
                self.at += 1
            self.at += 1
            return ("array", out)
        rest = self.until(",")
        if c == "s":
            return ("string", bytes.fromhex(rest).decode())
        if c == "i":
            return ("integer", int(rest))
        if c == "b":
            return ("boolean", rest == "1")
        token = bytes.fromhex(rest)
        if c == "f":
            v = float(token) if token[-1:] in b"fn" else self.m8.rust_float(token)
            return ("float", "nan" if math.isnan(v) else self.m8.float_bits(v))
        if c == "d":
            if self.first:
                i = self.m8.Input(token)
                return ("datetime", self.m8.date_time(i))
            return ("datetime", self.m11.parse_datetime(token))
        raise ValueError(f"unreadable dump at {self.at}: {self.text[:200]!r}")


def at_path(tree):
    for name in PATH.split("."):
        if tree[0] != "table" or name not in tree[1]:
            return None
        tree = tree[1][name]
    return tree


def show_value(node):
    """What the driver prints for the value at the path, floats and dates aside."""
    if node is None:
        return "-"
    kind, v = node
    if kind == "table":
        return "t"
    if kind == "array":
        # an array of tables is an array too, and never one of strings
        return "as" if all(x[0] == "string" for x in v) else "a"
    if kind == "string":
        return "s" + v.encode().hex()
    if kind == "integer":
        return "i%d" % v
    if kind == "boolean":
        return "b1" if v else "b0"
    return kind[0]


def reference(data, m8, m11):
    """(first, second, residual, value) as the two transcriptions have it."""
    a, b = m8.load(data), m11.load(data)
    if a[0] == "private" or b[0] == "private":
        return None
    first = ("ok", plain(a[1], m8)) if a[0] == "ok" else ("err", a[2])
    second = ("ok", plain(b[1], m8)) if b[0] == "ok" else ("err", b[1])
    if a[0] == "ok":
        residual = 1 if b[0] != "ok" else (0 if first == second else 3)
    else:
        residual = 2 if b[0] == "ok" else 0
    return first, second, residual, show_value(at_path(first[1]) if a[0] == "ok" else None)


def observed(line, m8, m11):
    """The driver's line in the form of `reference`; the line itself if unreadable."""
    try:
        return read_line(line, m8, m11)
    except (ValueError, AssertionError, IndexError) as e:
        return ("unreadable", str(e), line[:400])


def read_line(line, m8, m11):
    first, second, residual, value = line.split(" ")

    def side(text, is_first):
        if text[0] == "=":
            d = Dump(text, m8, m11, is_first)
            d.at = 1
            tree = d.node()
            assert d.at == len(text), "dump goes on"
            return ("ok", tree)
        if text[0] == "!":
            return ("err", bytes.fromhex(text[1:]).decode())
        return ("status", text)
    if value[0] in "fd":
        value = value[0]
    return side(first, True), side(second, False), int(residual), value


def tomllib_accepts(text):
    try:
        tomllib.loads(text)
        return True
    except (tomllib.TOMLDecodeError, RecursionError, ValueError):
        return False


def tomllib_reason(text, crate_accepts, message):
    """Why 0.8.23 and tomllib differ on this document."""
    if crate_accepts:
        if text.startswith("\ufeff"):
            return "crate accepts: a byte order mark at the start"
        if re.search(r"\d\d:\d\d:60", text):
            return "crate accepts: second 60"
        if re.search(r"\b0000-\d\d-\d\d", text):
            return "crate accepts: year 0"
        if re.search(r"[+-]23:59", text):
            return "crate accepts: an offset tomllib refuses"
        # toml_edit parser/state.rs descend_path: an array of tables gives its last
        # table without asking whether a header made it, and a table that a deeper
        # header made is not marked when a dotted key goes through it.
        if re.search(r"^\s*\[", text, re.M) and re.search(r"^[^=\[#]*\.[^=]*=", text, re.M):
            return "crate accepts: a dotted key through a table that a header made"
        return "UNEXPLAINED (crate accepts)"
    if "recursion limit exceeded" in message:
        return "crate refuses: more than 79 levels or key segments"
    if "too large to fit" in message or "too small to fit" in message:
        return "crate refuses: integer outside i64"
    if "invalid floating-point number\n" in message + "\n" and re.search(r"[eE]\+?\d|\d{300}", text):
        return "crate refuses: float overflow"
    if "duplicate key" in message:
        return "crate refuses: dotted key into a table a header made"
    if "invalid inline table" in message and re.search(r"([\w-]+\s*\.\s*){79}", text):
        return "crate refuses: more than 79 levels or key segments"
    return "UNEXPLAINED (crate refuses)"


def loose_inline(text):
    """Whether a line break, a comment or a trailing comma stands directly in `{ }`."""
    open_, last = [], ""
    for token in re.findall(r"'''.*?'''|\"\"\".*?\"\"\"|'[^'\n]*'|\"(?:[^\"\\\n]|\\.)*\"|[{}\[\]#\n,]", text, re.S):
        if open_ and open_[-1] == "{" and (token in "#\n" or (token == "}" and last == ",")):
            return True
        if token in "{[":
            open_.append(token)
        elif token in "}]" and open_:
            open_.pop()
        last = token
    return False


def residual_reason(text, first, second, residual):
    """Which entry of the residual list in NOTES.md puts this document in the set."""
    if residual == 1:
        if "floating-point number overflowed" in second[1]:
            return "only 0.8.23 accepts: a negative float that overflows"
        if "duplicate key" in second[1] and re.search(r"^\s*\[", text, re.M):
            return "only 0.8.23 accepts: a header for a table that a dotted key went through"
        return "UNEXPLAINED (only 0.8.23 accepts)"
    if residual == 3:
        if "\r\n" in text and ("'''" in text or '"""' in text):
            return "another value: CR LF in a multi-line string"
        return "UNEXPLAINED (another value)"
    message = first[1]
    if "duplicate key" in message:
        return "only 1.1.8 accepts: a dotted key into a table that a header made"
    if re.search(r"([\w-]+\s*\.\s*){79}", text):
        return "only 1.1.8 accepts: a key of 80 segments"
    if "recursion limit exceeded" in message:
        return "only 1.1.8 accepts: 80 levels"
    if "invalid escape sequence" in message and re.search(r"\\[ex]", text):
        return "only 1.1.8 accepts: an escape \\e or \\x"
    if re.search(r"\d\d:\d\d(?![:\d])", text) and "inline table" not in message:
        return "only 1.1.8 accepts: a time without seconds"
    if loose_inline(text):
        return "only 1.1.8 accepts: line break, comment or trailing comma in an inline table"
    return "UNEXPLAINED (only 1.1.8 accepts)"


MUTATIONS = [
    ("depth limit 81 in 0.8.23", [("crate08_model", "LIMIT = 80", "LIMIT = 81")]),
    ("depth limit 81 in 1.1.8", [("crate11_model", "LIMIT = 80", "LIMIT = 81")]),
    ("DEL allowed in comments and strings", [("crate08_model", "NON_EOL = (0x09, (0x20, 0x7E), NON_ASCII)", "NON_EOL = (0x09, (0x20, 0x7F), NON_ASCII)")]),
    ("DEL allowed in literal strings", [("crate08_model", "(0x28, 0x7E), NON_ASCII)", "(0x28, 0x7F), NON_ASCII)")]),
    ("\\e allowed in 0.8.23", [("crate08_model", "SIMPLE_ESCAPES = {98: b\"\\x08\",", "SIMPLE_ESCAPES = {101: b\"\\x1b\", 98: b\"\\x08\",")]),
    ("surrogates allowed", [("crate08_model", "0xD800 <= value <= 0xDFFF", "0xD801 <= value <= 0xDFFF")]),
    ("CR LF kept in ''' strings", [("crate08_model", "t[1].replace(b\"\\r\\n\", b\"\\n\")", "t[1]")]),
    ("CR LF dropped in 1.1.8", [("crate11_model", "out.extend(b\"\\r\\n\")", "out.extend(b\"\\n\")")]),
    ("i64 maximum off by one", [("crate08_model", "value > 2**63 - 1", "value > 2**63 - 2")]),
    ("i64 minimum off by one", [("crate08_model", "value < -2**63", "value < -2**63 + 1")]),
    ("minus infinity from digits refused", [("crate08_model", "lambda f: f != math.inf", "lambda f: not math.isinf(f)")]),
    ("minus infinity from digits accepted in 1.1.8", [("crate11_model", "math.isinf(f) and", "f == math.inf and")]),
    ("leap years without the 100 rule", [("crate08_model", "year % 100 != 0 or", "year % 100 != 1 or")]),
    ("second 60 refused", [("crate08_model", "time_second = ranged(0, 60)", "time_second = ranged(0, 59)")]),
    ("hour 24 accepted in an offset or time", [("crate08_model", "time_hour = ranged(0, 23)", "time_hour = ranged(0, 24)")]),
    ("seconds required in 1.1.8", [("crate11_model", "        if peek() == \":\":\n            at += 1\n            second = need(\"9\"", "        if True:\n            need(\":\", \"x\")\n            second = need(\"9\"")]),
    ("trailing comma refused in arrays", [("crate08_model", "        opt(literal(b\",\"))(i)\n", "        pass\n")]),
    ("trailing comma refused in 1.1.8 inline tables", [("crate11_model", "if state in (\"equals\", \"value\"):", "if state in (\"equals\", \"value\") or self.events[-1][0] == \",\":")]),
    ("array errors do not go back", [("crate08_model", "                if e.cut:\n                    raise\n                i.pos = start\n                return out\n            out.append(item)\n    return run\n\n\ndef dispatch", "                raise\n            out.append(item)\n    return run\n\n\ndef dispatch")]),
    ("dotted keys extend header tables", [("crate08_model", "        table = self.descend(self.current, path, True)\n        if table.dotted == (not path):", "        table = self.descend(self.current, path, True)\n        if False:")]),
    ("a dotted key does not mark tables in 1.1.8", [("crate11_model", "                    child.dotted = True\n", "                    pass\n")]),
    ("numbers in document order in 1.1.8", [("crate11_model", "sorted(node.items.items(), key=lambda kv: kv[0].encode())", "list(node.items.items())")]),
    ("[[header]] refused at once in 1.1.8", [("crate11_model", "                self.start_table(path, event[0] == \"[[\")\n", "                self.start_table(path, event[0] == \"[[\")\n                if event[0] == \"[[\":\n                    __import__(\"copy\").deepcopy(self).finish_table()\n")]),
    ("structure not checked first in 1.1.8", [("crate11_model", "to_tree(Decoder(data, structure(data)).document(), root=True)", "to_tree(Decoder(data, structure(data[:data.rfind(b\"\\n\") + 1])).document(), root=True) and to_tree(Decoder(data, structure(data)).document(), root=True)")]),
    ("unclosed arrays reported at the end in 1.1.8", [("crate11_model", "raise Report(\"unclosed array, expected `]`\", self.previous())", "raise Report(\"unclosed array, expected `]`\", token[1])")]),
    ("u64 numbers named i128 in 1.1.8", [("crate11_model", "elif 0 <= n < 2**64:", "elif 0 <= n < 2**63:")]),
    ("one caret for every span in 1.1.8", [("crate11_model", "carets = max(1, min(e.end - e.start,", "carets = max(1, min(1,")]),
    ("duplicate key without its table", [("crate08_model", "raise duplicate_in(k, self.path)", "raise duplicate_here(k)")]),
    ("header duplicates unquoted", [("crate08_model", "raise duplicate_in(default_repr(path[-1]), path[:-1])\n        self.current.implicit = False\n        self.current.dotted = False\n        self.is_array = False", "raise duplicate_in(path[-1], path[:-1])\n        self.current.implicit = False\n        self.current.dotted = False\n        self.is_array = False")]),
    ("columns in bytes", [("crate08_model", "column = len(data[line_start:index + 1].decode()) - 1", "column = index - line_start")]),
    ("one caret for every character", [("crate08_model", "highlight = min(end - start,", "highlight = min(1,")]),
    ("the last label wins", [("crate08_model", "labels[0]", "labels[-1]")]),
    ("exponents read without saturation", [("crate08_model", "if value < 0x10000:", "if True:")]),
    ("no byte order mark", [("crate08_model", "seq(opt(literal(b\"\\xef\\xbb\\xbf\")), ws,", "seq(ws,")]),
]


def encode(path, data):
    p = path.encode()
    return len(p).to_bytes(2, "big") + len(data).to_bytes(4, "big") + p + data


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--kamotsu", type=Path, required=True)
    parser.add_argument("--random", type=int, default=4000)
    parser.add_argument("--seed", type=int, default=823)
    parser.add_argument("--skip-build", action="store_true")
    parser.add_argument("--no-mutation", action="store_true")
    args = parser.parse_args()
    kamotsu = args.kamotsu.resolve(strict=True)

    documents = {}
    for name, data in corpus.real_files():
        documents.setdefault(data, name)
    for source, items in (("hand", corpus.handwritten()), ("cut", corpus.cut_and_changed()),
                          ("random", corpus.generated(args.random, args.seed))):
        for text in items:
            data = text.encode()
            documents.setdefault(data, source)
    names = list(documents.items())

    if not args.skip_build:
        subprocess.run([kamotsu, "--package", HERE, "build"], check=True)
    marked = [("a = 1\n\"" + MARKER + "\" = 2\n").encode(), ("[a]\n'" + MARKER + "' = 'x'").encode()]
    broken = [b"a = \"\xff\"", b"\xc3", b"a=1\xed\xa0\x80", b"a='\xf4\x90\x80\x80'", b"# \xc0\x80"]
    records = [encode(PATH, d) for d, _ in names] + [encode(PATH, d) for d in marked + broken]
    result = subprocess.run([HERE / "target/debug/tomlv1_vectors"], input=b"".join(records), stdout=subprocess.PIPE, check=True)
    lines = result.stdout.decode().splitlines()
    if len(lines) != len(records):
        raise SystemExit(f"{len(lines)} lines for {len(records)} records")

    m8, m11 = load_models()
    seen = [observed(line, m8, m11) for line in lines[:len(names)]]
    errors, classes, sources = [], Counter(), Counter()
    reasons, examples = Counter(), {}
    apart, shown = Counter(), {}
    for (data, name), got in zip(names, seen):
        want = reference(data, m8, m11)
        if want != got:
            errors.append((name, data, want, got))
        sources[name.split(" ")[0]] += 1
        classes[(want[0][0], want[1][0], want[2])] += 1
        text = data.decode()
        if want[2] != 0:
            reason = residual_reason(text, want[0], want[1], want[2])
            apart[reason] += 1
            shown.setdefault(reason, text)
        other = tomllib_accepts(text)
        if other != (want[0][0] == "ok"):
            reason = tomllib_reason(text, want[0][0] == "ok", want[0][1] if want[0][0] == "err" else "")
            reasons[reason] += 1
            examples.setdefault(reason, text)
    for data, line in zip(marked, lines[len(names):]):
        if line != "?4 ?4 4 -":
            errors.append(("marker key", data, "?4 ?4 4 -", line))
    for data, line in zip(broken, lines[len(names) + len(marked):]):
        if line != "?3 ?3 4 -":
            errors.append(("not UTF-8", data, "?3 ?3 4 -", line))
    if errors:
        print(f"{len(errors)} of {len(records)} documents differ", file=sys.stderr)
        for name, data, want, got in errors[:40]:
            print(f"  {name}: {data[:300]!r}\n    want {str(want)[:700]}\n    got  {str(got)[:700]}", file=sys.stderr)
        raise SystemExit(1)
    print(f"{len(names)} documents agree in tree or error text of both versions, residual class and value at `{PATH}` "
          f"({', '.join(f'{n} {k}' for k, n in sorted(sources.items()))}); {len(marked)} marker-key and {len(broken)} non-UTF-8 documents refused")
    for (a, b, c), n in sorted(classes.items()):
        print(f"  {n:6d}  0.8.23 {a}, 1.1.8 {b}, residual {c}")
    print("the residual set by reason:")
    for reason, n in sorted(apart.items()):
        print(f"  {n:6d}  {reason}   e.g. {shown[reason][:300 if 'UNEXPLAINED' in reason else 60]!r}")
    if any(r.startswith("UNEXPLAINED") for r in apart):
        raise SystemExit("a document in the residual set has no known reason")
    print("tomllib and the 0.8.23 transcription differ:")
    for reason, n in sorted(reasons.items()):
        print(f"  {n:6d}  {reason}   e.g. {examples[reason][:60]!r}")
    if any(r.startswith("UNEXPLAINED") for r in reasons):
        raise SystemExit("a difference from tomllib has no known reason")

    if args.no_mutation:
        return
    missed = []
    for name, changes in MUTATIONS:
        b8, b11 = load_models(changes)
        found = None
        for (data, source), got in zip(names, seen):
            if source == "random" or source == "cut":
                continue
            try:
                want = reference(data, b8, b11)
            except Exception as e:  # a broken reference may also crash
                want = repr(e)
            if want != got:
                found = data
                break
        if found is None:
            missed.append(name)
        print(f"  reference broken ({name}): {'not reported' if found is None else 'reported at ' + repr(found[:50])}")
    if missed:
        raise SystemExit("wrong verdict on a broken reference: " + "; ".join(missed))
    print(f"all {len(MUTATIONS)} broken references reported")


if __name__ == "__main__":
    main()
