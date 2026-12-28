"""Rust item helper used by the byte-pinned loop_cut.py recording.

The assumption audit is now implemented by lowering.sh assumption_ledger.
"""

import re


# Count source braces outside of Rust strings and comments.
TOKENS = re.compile(r"""//[^\n]*|/\*.*?\*/|"(?:\\.|[^"\\])*"|'(?:\\u\{[\da-fA-F]+\}|\\x[\da-fA-F]{2}|\\.|[^'\\\n])'|[{}]""", re.S)


def item(source, name):
    pattern = rf"^(?:[ \t]*pub(?:\([^)]*\))?\s+|[ \t]*)(?:struct|enum|fn)\s+{name}\b"
    matches = list(re.finditer(pattern, source, re.M))
    if len(matches) != 1:
        raise ValueError(f"expected exactly one Rust item named {name}")
    start = matches[0].start()
    depth = 0
    for token in TOKENS.finditer(source, matches[0].end()):
        if token[0] == "{":
            depth += 1
        if token[0] == "}":
            depth -= 1
            if depth == 0:
                return source[start:token.end()].strip()
    raise ValueError(f"unterminated Rust item {name}")

if __name__ == "__main__":
    import os
    from pathlib import Path
    import sys

    driver = Path(__file__).resolve().with_name("lowering.sh")
    os.execvp("bash", ["bash", str(driver), "assumption_ledger", *sys.argv[1:]])
