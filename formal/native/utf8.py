"""Print the independent symbolic observation of simdutf8::utf8_block.

The symbolic Core model is shared with core_verify.py. utf8_core.sh
renders and checks the lane proof from this observation.
"""
import json
from pathlib import Path
import struct
import sys

if __name__ == "__main__":
    sys.path.insert(0, str(Path(__file__).resolve().parent))

from core_binding import encoded


class VerificationError(ValueError):
    pass


def require(condition, text):
    if not condition:
        raise VerificationError(text)


class Routine:
    def __init__(self, address, code):
        self.base = address
        self.words = struct.unpack("<" + "I" * (len(code)//4), code)
        self.seen = set()

    def get(self, pc):
        require(pc % 4 == 0 and 0 <= pc < 4*len(self.words), "invalid UTF-8 program counter")
        self.seen.add(pc)
        return self.words[pc//4]

    def fixed(self, pc, words):
        # These are audited straight-line ABI, branch or pointer operations.
        # Arithmetic/data decisions are checked separately by interpretation.
        for i,w in enumerate(words):
            require(self.get(pc+4*i)==w, f"unexpected instruction at +0x{pc+4*i:x}")


def observe_block(core):
    """Run the independent Core interpreter before introducing lane predicates."""
    from core_expr import Terms
    from core_source import Core, inputs

    fid, = [i for i, fn in enumerate(core["fns"])
            if fn["name"] == {"module": "simdutf8", "name": "utf8_block"}]
    terms = Terms()
    args, regs, domain = inputs(core, core["fns"][fid], terms)
    source = Core(core, terms)
    returns, result = terms.outcomes(source.run(fid, args, domain), 1)
    return encoded(dict(current=regs[0].name, previous=regs[1].name, binders=terms.binders(),
                        lines=[[term.name, term.width, rhs] for term, rhs in terms.lines],
                        returns=returns.name, unfinished=source.unfinished.name, result=result.name))


if __name__ == "__main__":
    source, = sys.argv[1:]
    sys.stdout.buffer.write(observe_block(json.loads(Path(source).read_bytes())))
