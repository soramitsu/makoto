"""Link compact and fixed prefix writer diagnostics to its signed loop and span contract."""
from faults.remaining import fingerprint, name
from flow import words
from macho import require


def proof(image, core, entries, addresses):
    start, fn = next((start, core["fns"][index]) for start, index in entries.items()
                     if name(core["fns"][index]) == "payload::put_prefix")
    require(fingerprint(core, fn) == "6ba2f5b8826731c7a4c946fa28d840ede71b8bccedc66213cb22b5039eb524b4",
            "changed checked prefix writer Core")
    faults = sorted(addresses[start].items())
    require([site for _,site in faults] == ["payload::put_prefix#s19.bounds.1", "payload::put_prefix#s30.bounds.1",
                                            "payload::put_prefix#s11.overflow.1"], "changed prefix writer diagnostics")
    (body,_), (last,_), (carry,_) = faults
    raw = image._function_bytes(start)
    require(last + 40 == carry and carry + 40 == start + len(raw), "unexpected prefix writer diagnostic extent")
    code = words(raw[:last-start])
    args = f"prefixWriteBody {start} {(body-start)//4} {(last-start)//4} {(carry-start)//4}"
    return [
        f"def prefixWriteBody : Array Nat := #{code}",
        f"theorem prefixWriteCode : PrefixWriteFaults.certificate {args} = true := by",
        '  first | decide +kernel | fail "prefix writer entry, capacity or loop rejected"',
        "theorem prefixWriteFromEntry (pos len value : Word) (varint : Bool) :",
        "    let width := if !varint then 8 else if value < 128 then 1 else PrefixWriteFaults.count value.toNat+1",
        f"    (if PrefixWriteFaults.certificate {args} then some (PrefixWriteFaults.dispatch pos len value varint) else none) =",
        "    some (if pos.toNat+width ≤ len.toNat then .ok (pos+BitVec.ofNat 64 width) else .refused) := by",
        "  dsimp only",
        "  rw [prefixWriteCode, if_pos rfl, PrefixWriteFaults.dispatchSpec]",
    ], [dict(caller="payload::put_prefix", source_sites=[site for _,site in faults],
             diagnostic_pcs=[pc for pc,_ in faults], theorem="prefixWriteFromEntry",
             domain="All 64-bit input words, entry cursors and output lengths, in fixed and compact layouts. "
                    "Both compact loops use the same groups of seven. The native remaining length and "
                    "complemented cursor are preserved through every backedge. Success returns the end of the prefix.")]
