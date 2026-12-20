"""Fails when prost_utf8's copies of `cont`, `scalar_width` and `utf8_span` differ from std's.

prost/src/prost_utf8.spec.mkt copies the three spec functions from the toolchain's carried
std (makoto/std/text/src/string.spec.mkt) so that prost need not import std's `string`
module (see that file's header). The equality is by text, not by proof, so this script
compares each definition, from its first line (`spec fn NAME` or `pub spec fn NAME`) to the
closing brace at column 0, byte for byte.

    python3.12 -I -B conformance/std_utf8_drift.py [--std PATH]

Exit 0 when all three are equal, 1 when one differs or is missing.
"""

import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
COPY = os.path.join(HERE, "..", "src", "prost_utf8.spec.mkt")
STD = os.path.join(HERE, "..", "..", "..", "std", "text", "src", "string.spec.mkt")
NAMES = ("cont", "scalar_width", "utf8_span")


def definition(text, name):
    m = re.search(r"(?m)^(?:pub )?spec fn " + name + r"\b", text)
    if m is None:
        return None
    end = text.find("\n}\n", m.start())
    if end < 0:
        return None
    return text[m.start():end + 3]


def main(argv):
    std = STD
    if len(argv) == 3 and argv[1] == "--std":
        std = argv[2]
    elif len(argv) != 1:
        print(__doc__)
        return 2
    copy_text = open(COPY, encoding="utf-8").read()
    std_text = open(std, encoding="utf-8").read()
    bad = 0
    for name in NAMES:
        a, b = definition(copy_text, name), definition(std_text, name)
        if a is None or b is None or a != b:
            print("DIFFERS %s (copy %s, std %s)" % (name, "found" if a else "missing", "found" if b else "missing"))
            bad += 1
        else:
            print("same %s (%d bytes)" % (name, len(a)))
    print("drift: %d of %d differ; std file %s" % (bad, len(NAMES), os.path.normpath(std)))
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
