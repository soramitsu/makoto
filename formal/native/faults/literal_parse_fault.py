"""Bind the checked literal tag increment to entry lengths across both validation calls."""
from faults.remaining import fingerprint, name
from flow import words
from macho import require


def proof(image, core, entries, addresses):
    funcs = {name(core["fns"][fid]): (pc, core["fns"][fid]) for pc,fid in entries.items()}
    start, fn = funcs["literal::parse"]
    require(fingerprint(core,fn) == "4af44d590811a870e901558c4ba1aec38558dde423c32ef3a485ff92fde372ec",
            "changed checked literal parser Core")
    ((dest,site),) = addresses[start].items()
    require(site == "literal::parse#s65.overflow.1" and dest + 40 == start+len(image._function_bytes(start)),
            "unexpected literal parser diagnostic")
    utf = funcs["simdutf8::valid_utf8"][0]
    crc = funcs["literal::prefix_crc"][0]
    args = f"literalParseBody {start} {utf} {crc} {(dest-start)//4}"
    return [
        f"def literalParseBody : Array Nat := #{words(image.read(start,dest-start))}",
        f"theorem literalParseCode : LiteralParseFault.certificate {args} = true := by",
        '  first | decide +kernel | fail "checked literal parser capacity or cursor rejected"',
        "theorem parseFromEntry (tag len : Word) :",
        f"    ¬ (if LiteralParseFault.certificate {args} then LiteralParseFault.MachineReach literalParseBody tag len {(dest-start)//4} else True) := by",
        "  rw [literalParseCode,if_pos rfl]",
        "  intro trace",
        "  exact LiteralParseFault.noFault tag len (LiteralParseFault.fromMachine literalParseCode trace)",
    ], [dict(caller="literal::parse",source_sites=[site],diagnostic_pcs=[dest],theorem="parseFromEntry",
             domain="All ABI-valid tag and candidate lengths. Every reachable CFG path that passes the "
                    "entry check preserves the incoming tag length over byte comparisons and both returning calls.")]
