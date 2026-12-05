"""Check the inlined scalar-word overflow sites starting at their native entry arguments."""

from flow import words
from macho import require
from faults.remaining import fingerprint, name

FINGERPRINTS = {
    "encoder::write_word": "83636983719ad188b1702836a1024d71dd7c0c6f3cde30cd166f73cd367f03c9",
    "encoder::write_nonzero": "e462db36f6863896fbbb72465b5949e44e1c90d4419487a997cae9b9ab236490",
    "payload::write_word": "0bb5bcfda85658da4f4ca6cff2aeb1e432778d13025e5ed14a780a21e3487c3d",
    "payload::write_nonzero": "bb1a74a2603168f187c037a1ddd71d80c445313d754e3f8db84ad17f130a4f36",
    "payload::write_signed": "ff8ac12c120e681025facf753f324f179982726ee109a416ba09276390fca309",
}


def proof(image, core, entries, addresses):
    lines, rows = ["section", "set_option maxRecDepth 65536", "set_option maxHeartbeats 4000000"], []
    functions = {name(core["fns"][i]): (start, core["fns"][i]) for start, i in entries.items()}
    for caller, digest in sorted(FINGERPRINTS.items()):
        start, fn = functions[caller]
        require(fingerprint(core, fn) == digest, "changed scalar word writer Core " + caller)
        ((dest, site),) = addresses[start].items()
        raw = image._function_bytes(start)
        require(site == "payload::write_word#s23.overflow.1" and dest + 40 == start + len(raw),
                "unexpected checked word writer diagnostic")
        code = f"wordBody{start}"
        offset = (dest - start) // 4
        enc = str(caller.startswith("encoder::")).lower()
        label = f"wordAtEntry{start}"
        lines += [
            f"def {code} : Array Nat := #{words(raw[:dest-start])}",
            f"theorem wordCert{start} : WordWindows.certificate {code} {offset} {enc} = true := by",
            # Keep kernel reduction on success. Its default diagnostic unfolds the entire state
            # table a second time in the elaborator on failure, obscuring the rejected routine.
            f'  first | decide +kernel | fail "word cursor provenance rejected for {code}"',
            f"theorem {label} (cur len width : Word) (s : WordWindows.At)",
            f"    (r : WordWindows.Run {code} {offset} {enc} cur len width s) : s.pc ≠ {offset} :=",
            f"  WordWindows.fromEntry wordCert{start} r",
        ]
        rows.append(dict(caller=caller, source_sites=[site], diagnostic_pcs=[dest], theorem=label,
                         domain="All Usize widths, cursors and output lengths, arbitrary signed or unsigned "
                                "data values and encoder states, with a live writable ABI slice and descriptor. "
                                "The invariant covers every iteration of the native byte-store loop."))
    lines.append("end")
    return lines, rows
