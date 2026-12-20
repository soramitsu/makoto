"""Generate the constant tables of src/huffman.mkt and src/hpack.mkt from h2ref.

Run: python3.12 -B gen_tables.py [--check]
Rewrites the text between the GENERATED markers in place, or with --check exits 1 when
the files differ from what would be generated.
"""

import sys
from pathlib import Path

import h2ref

ROOT = Path(__file__).resolve().parent.parent
BEGIN = "// BEGIN GENERATED TABLES (conformance/gen_tables.py)"
END = "// END GENERATED TABLES"


def array(name, ty, values, per_line=16):
    lines = ["const %s: [%s; %d] = [" % (name, ty, len(values))]
    for i in range(0, len(values), per_line):
        lines.append("    " + ", ".join(str(v) for v in values[i:i + per_line]) + ",")
    lines.append("];")
    return "\n".join(lines)


def bytes_const(name, data):
    lit = "".join(chr(b) if 32 <= b < 127 and chr(b) not in '"\\' else "\\x%02x" % b
                  for b in data)
    return 'const %s: [u8; %d] = b"%s";' % (name, len(data), lit)


def huffman_tables():
    lengths = h2ref.HUFFMAN_LENGTHS
    codes = h2ref.HUFFMAN_CODES
    order = sorted(range(257), key=lambda s: (lengths[s], s))
    first = [0] * 31
    count = [0] * 31
    base = [0] * 31
    for i, sym in enumerate(order):
        n = lengths[sym]
        if count[n] == 0:
            first[n] = codes[sym]
            base[n] = i
        count[n] += 1
    out = [
        "/// Code length of each symbol (RFC 7541 Appendix B), EOS last.",
        array("LEN", "u8", lengths),
        "/// Canonical code of each symbol.",
        array("CODE", "u32", codes, 8),
        "/// First code of each length, the number of codes of that length, and where they",
        "/// start in SYMS.",
        array("FIRST", "u32", first, 8),
        array("COUNT", "u16", count),
        array("BASE", "u16", base),
        "/// Symbols ordered by code length, then by value.",
        array("SYMS", "u16", order),
    ]
    return "\n".join(out)


def static_tables():
    names = b"".join(n for n, _ in h2ref.STATIC_TABLE)
    values = b"".join(v for _, v in h2ref.STATIC_TABLE)
    noff = [0]
    voff = [0]
    for n, v in h2ref.STATIC_TABLE:
        noff.append(noff[-1] + len(n))
        voff.append(voff[-1] + len(v))
    out = [
        "/// The static table (RFC 7541 Appendix A): entry i spans NAME_OFF[i-1]..NAME_OFF[i] of",
        "/// NAMES and VALUE_OFF[i-1]..VALUE_OFF[i] of VALUES.",
        bytes_const("NAMES", names),
        bytes_const("VALUES", values),
        array("NAME_OFF", "u16", noff),
        array("VALUE_OFF", "u16", voff),
    ]
    return "\n".join(out)


def splice(path, body, check):
    text = path.read_text()
    a = text.index(BEGIN) + len(BEGIN)
    b = text.index(END)
    new = text[:a] + "\n" + body + "\n" + text[b:]
    if check:
        return new == text
    path.write_text(new)
    return True


def main():
    check = "--check" in sys.argv
    ok = splice(ROOT / "src" / "huffman.mkt", huffman_tables(), check)
    ok = splice(ROOT / "src" / "hpack.mkt", static_tables(), check) and ok
    if check and not ok:
        print("generated tables are stale")
        sys.exit(1)
    print("tables", "current" if check else "written")


if __name__ == "__main__":
    main()
