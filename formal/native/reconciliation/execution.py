"""Serialize the extracted bytes and candidate normal forms for the Lean interpreter."""
import hashlib
from pathlib import Path
import struct

if __package__:
    from . import arm
else:
    import arm


def candidate(tree):
    # The normal form of an instruction segment branches on symbolics
    # before returning its Option. No leaf may represent a stuck state.
    return tree.replace("(.more ", "(some <| .more ").replace("(.ret ", "(some <| .ret ")


def generate(raw):
    entry, iteration, _ = arm.lift(raw)
    return serialize(raw, entry, iteration, "Execution.lean.in")


def serialize(raw, entry, iteration, template_name):
    words = [w for (w,) in struct.iter_unpack("<I", raw)]
    template = Path(__file__).with_name(template_name).read_text(encoding="utf-8")
    code = (template.replace("@BYTES@", ", ".join(map(str, raw)))
                    .replace("@WORDS@", ", ".join(map(hex, words)))
                    .replace("@ENTRY@", candidate(entry))
                    .replace("@ITERATION@", candidate(iteration)))
    return code, {"bytes": len(raw), "words": len(words),
                  "sha256": hashlib.sha256(raw).hexdigest()}
