"""Link checked collection and span-reader arithmetic to the prefix reader's returned cursor."""

from faults.remaining import fingerprint, name
from flow import signed, words
from length_read import get_prefix
from macho import require
from utf8 import Routine


def proof(image, core, entries, addresses):
    funcs = {name(core["fns"][i]): (s, core["fns"][i]) for s, i in entries.items()}
    for key, digest in {
        "payload::get_span": "c417c2e072ca2923010e4dc76ad65220ed259e7c4a5fbce296177b9885155c70",
        "payload::get_prefix": "bcd0160c9e5bc395f0cf96a040c68f4825ac2f4f158c5686326458069792b334",
        "payload::read_word": "627c5d9b845d301412732327159fca2fae398385b793fd3e12958e246af73863",
        "collections::open_sequence": "44953f31464597607702f3386d7bf69016fa525eb41ad8871998a9d1ed111d2f",
        "collections::open_map": "f5f9241c29215402d935509d9fbc93a69d69def418330ac66f19694ce647fb90",
        "collections::open_entries": "3f8f162c9860863318669fdba0f20457bf6ecd289c8141c70de91960e8940c18",
    }.items():
        require(fingerprint(core, funcs[key][1]) == digest, "changed collection opening Core " + key)
    helper, _ = funcs["payload::get_prefix"]
    fixed, _ = funcs["payload::read_word"]
    raw_word = image._function_bytes(fixed)
    word_stop = min(addresses[fixed])-fixed
    # This common checked-image lifter decodes all 99 instructions, the fixed-width call,
    # every success-store cursor and both operands of each compact input-bounds branch.
    routine = Routine(helper,image._function_bytes(helper))
    try:
        decisions = get_prefix(routine,fixed)
    except ValueError as e:
        raise ValueError("changed checked collection prefix reader: " + str(e)) from e
    actions = {"fail":".fail", "done":".stop", "more":".more"}
    lines = ["section", "set_option maxRecDepth 65536", "set_option maxHeartbeats 4000000",
             f"def openWordCode : List Nat := {words(raw_word[:word_stop])}",
             f"theorem openWordCertified : (wordRoutes {fixed} openWordCode).isSome := by",
             '  first | decide +kernel | fail "fixed collection prefix reader rejected"',
             "def openPrefixAction (i byte : Nat) : OpenWindows.Action := match i with"]
    for i, row in enumerate(decisions):
        clause = actions[row[-1]]
        for j in range(254,-1,-1):
            if row[j] != row[j+1]:
                clause = f"if byte < {j+1} then {actions[row[j]]} else {clause}"
        lines.append(f"  | {i} => {clause}")
    lines += ["  | _ => .fail"]
    rows = []
    for key in ("collections::open_sequence","collections::open_map","collections::open_entries"):
        start, _ = funcs[key]
        ((dest, site),) = addresses[start].items()
        require(site == "collections::open_entries#s10.overflow.1", "unexpected collection-opening fault")
        raw = image._function_bytes(start)
        require(dest+40 == start+len(raw), "unexpected collection-opening fault extent")
        private = key.endswith("::open_entries")
        branch = 17 if private else 16
        code = words(raw[:dest-start])
        # The lifted CBZ must skip this fault for the no-value path; all routes are rechecked in Lean.
        no_value = branch+signed((code[branch]>>5)%2**19,19)
        var = f"openBody{start}"
        args = f"{var} {start} {helper} {no_value} {(dest-start)//4} {str(private).lower()}"
        label = f"openAtEntry{start}"
        lines += [
            f"def {var} : Array Nat := #{code}",
            f"theorem openCert{start} : OpenWindows.certificate {args} = true := by",
            f'  first | decide +kernel | fail "collection-opening post-call cursor rejected for {var}"',
            f"theorem {label} (trace : List Nat) (t : ScalarWindows.Trace {var} {(dest-start)//4} 0 trace)",
            "    (input : Nat → Fin 256) (at_ stop len : Word) (layout : BitVec 32) :",
            f"    (if (wordRoutes {fixed} openWordCode).isSome then",
            f"      OpenWindows.underflow {args} trace openPrefixAction input at_ stop len layout else true) = false := by",
            f"  rw [if_pos openWordCertified]",
            f"  exact OpenWindows.fromEntry openCert{start} t _ _ _ _ _ _",
        ]
        rows.append(dict(caller=key, source_sites=[site], diagnostic_pcs=[dest], theorem=label,
                         domain="Arbitrary ABI-valid input bytes, cursor, logical end, length and layout. "
                                "The linked fixed and compact prefix readers bound every successful "
                                "returned cursor by the original end. The indirect result is private."))
    start, _ = funcs["payload::get_span"]
    diagnostics = sorted(addresses[start].items())
    require([site for _,site in diagnostics] == ["payload::get_span#s4.overflow.1", "payload::get_span#s14.overflow.1"],
            "changed span-reader diagnostics")
    (sub,_), (add,_) = diagnostics
    raw = image._function_bytes(start)
    require(sub + 40 == add and add + 40 == start + len(raw), "unexpected span-reader fault extent")
    args = f"spanReadBody {start} {helper} {(sub-start)//4} {(add-start)//4}"
    lines += [
        f"def spanReadBody : Array Nat := #{words(raw[:sub-start])}",
        f"theorem spanReadCode : SpanReadFaults.certificate {args} = true := by",
        '  first | decide +kernel | fail "span-reader cursor or capacity rejected"',
        "theorem spanReadFromEntry (input : Nat → Fin 256) (cursor stop len : Word) (varint : Bool) (size : Word) :",
        f"    (if (wordRoutes {fixed} openWordCode).isSome ∧ SpanReadFaults.certificate {args} then",
        "      some (SpanReadFaults.dispatch openPrefixAction input cursor stop len varint size) else none) =",
        "      some .returned := by",
        "  simp only [openWordCertified, spanReadCode, and_self, if_true, Option.some.injEq]",
        "  exact SpanReadFaults.returns _ _ _ _ _ _ _",
    ]
    rows.append(dict(caller="payload::get_span", source_sites=[site for _,site in diagnostics],
                     diagnostic_pcs=[pc for pc,_ in diagnostics], theorem="spanReadFromEntry",
                     domain="Every prefix is bounded by the ABI logical end. For any returned 64-bit size, "
                            "the span reader checks remaining capacity before adding the returned cursor and size."))
    return lines+["end"], rows
