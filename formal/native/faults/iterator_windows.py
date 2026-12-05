"""Check the iterator's remaining-count provenance through linked shared-slice reader calls."""

from faults.remaining import fingerprint, name
from flow import words
from macho import require


def proof(image, core, entries, addresses):
    functions = {name(core["fns"][i]): (start, core["fns"][i]) for start, i in entries.items()}
    helper, fn = functions["payload::get_span"]
    require(fingerprint(core, fn) == "c417c2e072ca2923010e4dc76ad65220ed259e7c4a5fbce296177b9885155c70",
            "changed shared-slice iterator callee")
    lines = ["section", "set_option maxRecDepth 65536", "set_option maxHeartbeats 4000000"]
    rows = []
    for local, suffix, digest in (
        ("next_element", "s23", "69e865decdcff54e8451a489dfc7f3cea74d68b74cd97ff9302597d902d0c38a"),
        ("next_entry", "s33", "05ca52ed560809250accda6a403699dee8764856e31c8a79a154b8a603aa9efb"),
    ):
        caller = "collections::" + local
        start, fn = functions[caller]
        require(fingerprint(core, fn) == digest, "changed checked iterator Core " + caller)
        ((dest, site),) = addresses[start].items()
        raw = image._function_bytes(start)
        require(site == f"{caller}#{suffix}.overflow.1" and dest + 40 == start + len(raw),
                "unexpected checked iterator decrement diagnostic")
        offset = (dest-start)//4
        code = f"iteratorBody{start}"
        args = f"{code} {start} {helper}"
        label = f"iteratorAtEntry{start}"
        lines += [
            f"def {code} : Array Nat := #{words(raw[:dest-start])}",
            f"theorem iteratorCert{start} : IteratorWindows.certificate {args} {offset} = true := by",
            f'  first | decide +kernel | fail "iterator field provenance rejected for {code}"',
            f"theorem {label} (remaining : Word) (row : List Nat) (t : ScalarWindows.Trace {code} {offset} 0 row) :",
            f"    ¬ ∃ guards, IteratorWindows.tests {args} IteratorWindows.initial row = some guards ∧",
            f"      ∀ g ∈ guards, IteratorWindows.holds remaining g :=",
            f"  IteratorWindows.fromEntry iteratorCert{start} remaining t",
        ]
        rows.append(dict(caller=caller, source_sites=[site], diagnostic_pcs=[dest], theorem=label,
                         domain="Every ABI-valid exclusive Entries iterator and separate shared data slice. "
                                "All returning get_span calls take private stack result storage, preserve "
                                "callee-saved registers and respect the certified read-only data reference."))
    return lines + ["end"], rows
