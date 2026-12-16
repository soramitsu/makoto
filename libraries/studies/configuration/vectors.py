"""Compare the pinned TOML reader with the offline Rust reference on 2,016 queries."""
import argparse
import os
from pathlib import Path
import runpy
import struct
import subprocess
import tempfile

if __package__:
    from . import check
else:
    import check


def build_cases():
    cases = []

    def add(group, doc, query="x", expected=None):
        if isinstance(doc, str):
            doc = doc.encode()
        cases.append((group, doc, query.encode(), expected))

    # The second inline binding requires an actual namespace lookup.
    # Include a valid new key, duplicates and malformed tails side by side.
    for value in (
        "1", "0", "true", "false", '""', '"v"', "[]", "[[]]", "[1, # z\n 2,]",
        "[{a=1,b=2}]", "[{a=1,b=}]", "[{a=1,b=2}, {a=1,b=2}]",
        r'[{a=1,"\u0061"=2}]', "[{a.b=1,a.c=2}]", "[{a.b=1,a.b=2}]",
        "[{a.b=1,a=2}]", "[{a=1,a=2}]", "[{a=1,b=2},]x", "{x=1,y=2}",
        "[{}, 3]", "[{a=1,b=2},,]", "[{a=1}, {a=2}, {a=3}]",
        "[{a=1,b=2},3]", "[{a=1,b=2} 3]", "[{a=1,b=2}] ]",
        "[{a=1,b=2},", "[{a=1,b=2,}]", "[{a=1,b=2 # comment\r\n}]",
        "[{ a=1, b=[1,,2] }]", "[{a={x=1,y=2},b=3}]",
        "[{a={x=1,x=2},b=3}]", "[{a=[1],b=2}, {b=2,a=3}]", "[{x=1, x.y=2}]",
        "[{a=1, b=0x}]", "[{a=1, b=1}]\n#ok", "[{a=1, b=2,, c=3}]",
    ):
        for p in ("x", '"x"', r'"\u0078"'):
            add("scalar-and-inline", f"{p}={value}")
            add("section", f"[g]\n{p}={value}", "g.x")
            add("new-row", f"[[g]]\n{p}={value}\n[[g]]\n{p}=3", "g.x")
            add("duplicate", f"{p}=3\n{p}={value}")
            add("same-row-duplicate", f"[[g]]\n{p}=3\n{p}={value}", "g.x")

    # Dot separators, section prefixes, equivalent escaped names and row state.
    for src, full in (
        ("a", "a"), ("abc", "abc"), ("abc_123", "abc_123"), ('"café"', "café"),
        (r'"\U0001F680"', "🚀"), (r'"\u0061"', "a"), ("'⊥'", "⊥"), ('"日本語"', "日本語"),
    ):
        for tail, plain in (
            ("x", "x"), (r'"\u0062"', "b"), ("x-y_3", "x-y_3"), (r'"x\U0001F680"', "x🚀")
        ):
            path = full + "." + plain
            for sep in (".", " . ", "\t.\t"):
                add("dotted", f"{src}{sep}{tail} = 42", path)
                add("quoted-duplicate", f'{src}{sep}{tail} = 42\n"{full}"."{plain}"=11', path)
                add("promote-implied", f"[{src}{sep}{tail}]\nx=1\n[{src}]\nleaf=true", path + ".x")
            add("quoted-member", f"[{src}]\n {tail} = 2\r\n", path)
            add("reopen", f"[[{src}]]\n {tail} = true\n[[{src}]]\n {tail} = false", path)
            add("reopen-descendant", f"[[{src}]]\n [{src}.{tail}]\nx=1\n[[{src}]]\n [{src}.{tail}]\nx=2", path + ".x")
            add("same-header-duplicate", f'[{src}]\n {tail} = true\n "{plain}" = false', path)

    # Cross four-byte and eight-byte boundaries in decoded UTF-8.
    sizes = (0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15, 16, 17, 31, 32, 33, 63, 64, 65,
             126, 127, 128, 129, 252, 253, 254, 255)
    for nb in sizes:
        for letter in ("a", "🚀", "é"):
            src = "a" * nb + letter
            escaped = "a" * nb + "\\U%08x" % ord(letter)
            if len(src.encode()) > 255:
                continue
            add("byte-boundaries", f'"{escaped}"=1', src)
            add("byte-boundary-duplicate", f'"{escaped}"=1\n"{src}"=2', src)

    for nb in range(505, 514):
        a = "a" * nb
        for tail, extra in (("x", 1), ('"é"', 2), (r'"\u0061"', 1), (r'"\U0001F680"', 4)):
            outcome = b"ok" if nb + extra + 1 <= 512 else b"refused"
            add("section-limit", f"[{a}]\n{tail}=1", expected=outcome)
            add("dotted-limit", f"{a}.{tail}=1", expected=outcome)
        outcome = b"ok" if nb <= 512 else b"refused"
        add("bare-limit", f"{a}=1", expected=outcome)
        add("quoted-limit", f'"{a}"=1', expected=outcome)
        add("long-duplicate", f'"{a}"=1\n{a}=2', expected=b"refused")

    for key in ('"x.y"', r'"x\u002ey"', r'"x\U0000002ey"', r'"x\x2ey"', '""', "''"):
        for doc in (f"{key}=1", f"[{key}]\nx=1", f"x=[{{a=1,{key}=2}}]", f"x=[{{{key}=1}}]"):
            add("unrepresentable", doc, expected=b"refused")
    for bad in (b"\xff", b"\xc0\x80", b"\xf4\x90\x80\x80", b"\xe2"):
        for fmt in (b'"%s"=1', b'x=[{a=1,b="%s"}]', b'x=1 # %s'):
            add("bad-utf8", fmt % bad)

    # Query an absent field to avoid the recursive display depth limit.
    for depth in (1, 2, 7, 8, 9, 30, 31, 32, 33, 34):
        add("array-depth", "y=" + "[" * depth + "1" + "]" * depth,
            expected=b"ok" if depth <= 32 else b"refused")
        add("mixed-depth", "y=" + "[" * depth + "{a=1,b=2}" + "]" * depth,
            expected=b"ok" if depth < 32 else b"refused")
    for n in (4094, 4095, 4096):
        outcome = b"ok" if n <= 4095 else b"refused"
        add("document-nodes", "".join(f"k{i}=1\n" for i in range(n)), expected=outcome)
        add("inline-tables", "y=[" + ",".join("{}" for _ in range(n)) + "]", expected=outcome)
    for n in (2047, 2048):
        add("inline-key-nodes", "y=[" + ",".join("{a=1}" for _ in range(n)) + "]",
            expected=b"ok" if n <= 2047 else b"refused")
    return cases


def deep_cases():
    for depth in (3, 4, 5, 7, 8, 15, 16, 31):
        stem = ".".join("k" + str(i) for i in range(depth - 1))
        for end in ("a", "'a'", r'"\u0061"'):
            full = f"{stem}.{end}"
            for suffix, outcome in (
                ("", b"ok([()])"),
                (f",{stem}.b=2", b"ok([()])"),
                (f",{stem}.a=2", b"refused"),
                (f",{stem}.b=", b"refused"),
                (f",{stem}=2", b"refused"),
                (f",{full}.tail=3", b"refused"),
                (f",{stem}.b=[1,,2]", b"refused"),
            ):
                yield f"x=[{{{full}=1{suffix}}}]".encode(), outcome
            yield f"x=[{{{full}=1}},{{{full}=2}}]".encode(), b"ok([()()])"


def path_boundaries():
    # Count dots and decoded UTF-8 bytes. Escapes in the source spelling
    # must not consume additional space in the reader's path buffer.
    for depth in (3, 79, 80, 81, 127, 128, 255, 256, 257):
        stem = "j." * (depth - 1)
        for width in sorted({len(stem) + 1, 511, 512, 513, 514}):
            size = width - len(stem)
            if size < 1:
                continue
            leaf = "v" * size
            spellings = [(leaf, leaf), (r'"\u0076' + leaf[1:] + '"', leaf)]
            if size >= 2:
                spellings.append((r'"\u03B2' + leaf[2:] + '"', '"β' + leaf[2:] + '"'))
            for spelling, canonical in spellings:
                if len((stem + canonical.strip('"')).encode()) != width:
                    raise ValueError("Unexpected decoded path width")
                for tail, valid in (("", True), (f",{stem}w=2", True),
                                    (f",{stem}{canonical}=2", False),
                                    (f",{stem[:-1]}=2", False)):
                    doc = ("x=[{" + stem + spelling + "=1" + tail + "}]").encode()
                    # The pinned Rust driver has a different nesting limit.
                    native = b"ok([()])" if valid and width <= 512 else b"refused"
                    rust = b"ok([()])" if valid and depth <= 80 else b"refused"
                    yield "path boundary", doc, b"x", native, rust


def queries(driver):
    # Keep the stock driver's syntax verdicts. The extended corpus specifies
    # its own expectations only for intentional exclusions and capacity limits.
    for case in driver["cases"]():
        doc = case.document.encode() if isinstance(case.document, str) else case.document
        yield (case.name, doc, case.path.encode(),
               b"refused" if case.outcome == "outside" else None, case.outcome)
    for group, doc, path, outcome in build_cases():
        yield group, doc, path, outcome, None
    for doc, expected in deep_cases():
        yield "deep inline", doc, b"x", None, expected
    yield from path_boundaries()


def compare(driver, rust, native):
    vectors = list(queries(driver))
    if len(vectors) != 2016 or len({(d, p) for _, d, p, _, _ in vectors}) != len(vectors):
        raise ValueError("Unexpected TOML corpus size or repeated query")
    payload = b"".join(struct.pack("<BH", len(p), len(d)) + p + d for _, d, p, _, _ in vectors)
    def run(binary):
        return subprocess.run([binary], input=payload, check=True, stdout=subprocess.PIPE).stdout.splitlines()

    reference = run(rust)
    actual = run(native)
    independent = boundaries = 0
    for row, ref, got in zip(vectors, reference, actual, strict=True):
        name, doc, path, override, verdict = row
        if isinstance(verdict, str) and (ref == b"refused") != (verdict == "malformed"):
            raise AssertionError(f"Rust changed its syntax verdict on {name}")
        if isinstance(verdict, bytes) and ref != verdict:
            raise AssertionError(f"Rust returned {ref!r} for {doc!r}, expected {verdict!r}")
        expected = ref if override is None else override
        if name == "path boundary":
            boundaries += 1
        elif override is not None:
            independent += 1
        if got != expected:
            raise AssertionError(f"{name}, {path!r} in {doc[:256]!r}, expected {expected!r}, got {got!r}")
    if (independent, boundaries) != (157, 456):
        raise ValueError("Changed count of reader-specific limits and exclusions")
    print(f"{len(vectors) - independent - boundaries} Rust comparisons, "
          f"{independent} profile checks and {boundaries} path boundary checks passed.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--kamotsu", required=True, type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="toml-vectors-") as tmp:
        root = Path(tmp)
        check.export(root / "sources")
        package = root / "sources/toml/conformance"
        driver = runpy.run_path(str(package / "compare.py"))
        rust = root / "reference"
        subprocess.run(["cargo", "build", "--quiet", "--locked", "--offline", "--target-dir", rust],
                       cwd=package, check=True)
        env = dict(PATH="/usr/bin:/bin:/usr/sbin:/sbin", HOME=tmp, ELAN_HOME=str(root / "noelan"),
                   KAMOTSU_EVIDENCE_CACHE="off", RUST_MIN_STACK="16777216",
                   KAMOTSU_JOBS=os.getenv("KAMOTSU_JOBS", "5"))
        subprocess.run([args.kamotsu.resolve(), "build"], cwd=package, env=env, check=True)
        compare(driver, rust / "debug/toml-reference", package / "target/debug/toml_vectors")


if __name__ == "__main__":
    main()
