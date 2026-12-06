"""Decode callers that save the checked prefix-writer result for their last cursor addition."""
from faults.remaining import fingerprint, name
from flow import words
from macho import require


def proof(image, core, entries, addresses, stubs):
    funcs = {name(core["fns"][fid]): (pc, core["fns"][fid]) for pc,fid in entries.items()}
    start, fn = funcs["text::write"]
    require(fingerprint(core,fn) == "fb586e8dd8ba856bf3f20ac40c7e920606ed2cc053c8d060e465f9654d3564fa",
            "changed text writer Core")
    ((dest,site),) = addresses[start].items()
    require(site == "text::write#s32.overflow.1", "changed text writer overflow")
    raw = image._function_bytes(start)
    require(dest + 40 == start + len(raw), "unexpected text writer diagnostic extent")
    put = funcs["payload::put_prefix"][0]
    faults = sorted(addresses[put])
    prefix = f"prefixWriteBody {put} " + " ".join(str((pc-put)//4) for pc in faults)
    copy = funcs["text::copy"][0]
    args = f"textWriteBody {start} {put} {copy} {(dest-start)//4}"
    lines = [
        f"def textWriteBody : Array Nat := #{words(raw[:dest-start])}",
        f"theorem textWriteCode : SpanWriteFaults.textCertificate {args} = true := by",
        '  first | decide +kernel | fail "text writer entry guard or returned cursor rejected"',
        "theorem textWriteCarry (pos len size : Word) (varint : Bool) :",
        f"    (if PrefixWriteFaults.certificate {prefix} && SpanWriteFaults.textCertificate {args} then",
        "      SpanWriteFaults.textCarry pos len size varint else true) = false := by",
        "  simp only [prefixWriteCode,textWriteCode,Bool.and_self,if_true]",
        "  exact SpanWriteFaults.noTextCarry _ _ _ _",
    ]
    rows = [dict(caller="text::write", source_sites=[site], diagnostic_pcs=[dest], theorem="textWriteCarry",
             domain="Arbitrary text used counts and output lengths and cursors, in every legal layout. "
                    "The exact saved prefix result and text size fit the output even across a returning copy call.")]

    start, fn = funcs["payload::put_span"]
    require(fingerprint(core,fn) == "d43ceafe3e5ee7ee3638ea9855352f29c6228262c5e5042d93c57fcfefff72c8",
            "changed checked span writer Core")
    faults = sorted(addresses[start].items())
    require([site for _,site in faults] == ["payload::copy_bytes#s5.bounds.1", "payload::put_span#s9.overflow.1",
                                            "payload::put_span#s22.overflow.1"], "changed span writer faults")
    (bounds,_), (head,_), (tail,_) = faults
    raw = image._function_bytes(start)
    require(bounds+40 == head and head+40 == tail and tail+40 == start+len(raw), "unexpected span writer fault extent")
    args = (f"spanWriteBody {start} {put} {stubs['_memcpy']} {stubs['_memmove']} "
            f"{(bounds-start)//4} {(head-start)//4} {(tail-start)//4}")
    lines += [
        f"def spanWriteBody : Array Nat := #{words(raw[:bounds-start])}",
        f"theorem spanWriteCode : SpanWriteFaults.spanCertificate {args} = true := by",
        '  first | decide +kernel | fail "span writer prefix or copy route rejected"',
        "theorem spanWriteGuards (pos len size : Word) (varint fast vector : Bool) :",
        f"    (if PrefixWriteFaults.certificate {prefix} && SpanWriteFaults.spanCertificate {args} then",
        "      some (SpanWriteFaults.spanFault pos len size varint fast vector) else none) = some none := by",
        "  simp only [prefixWriteCode,spanWriteCode,Bool.and_self,if_true,Option.some.injEq]",
        "  exact SpanWriteFaults.noSpanFault _ _ _ _ _ _",
    ]
    rows.append(dict(caller="payload::put_span", source_sites=[site for _,site in faults],
                     diagnostic_pcs=[pc for pc,_ in faults], theorem="spanWriteGuards",
                     domain="Arbitrary ABI-valid slice lengths, cursors and layout. Prefix reservation and "
                            "the linked prefix writer's returned cursor bound both additions and every "
                            "scalar or vector copy iteration, including either Darwin byte-copy arm."))
    return lines, rows
