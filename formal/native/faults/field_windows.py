"""Bind all five checked finish_field faults and its returning calls to their linked machine blocks."""

from faults.remaining import fingerprint, name
from flow import words
from macho import require


def proof(image, core, entries, addresses, stubs):
    caller = "payload::finish_field"
    functions = {name(core["fns"][i]): (start, core["fns"][i]) for start, i in entries.items()}
    start, fn = functions[caller]
    require(fingerprint(core, fn) == "1dcacfa775a44f5cc2173834ace5b9f6e01d114e0a64147d9f0b19945f0300dc",
            "changed checked field finalization Core")
    sites = addresses[start]
    suffixes = ["s38.overflow.1", "s39.bounds.1", "s16.overflow.1", "s17.overflow.1", "s47.overflow.1"]
    offsets = [115, 125, 135, 145, 155]
    require(sites == {start+4*off: caller+"#"+suffix for off, suffix in zip(offsets, suffixes)},
            "changed field finalization fault destinations")
    raw = image._function_bytes(start)
    require(len(raw) == (offsets[-1]+10)*4, "unexpected checked field routine extent")
    prefix, _ = functions["payload::put_prefix"]
    code = f"fieldBody{start}"
    label = f"fieldAtEntry{start}"
    target = f"fieldTargets{start}"
    lines = [
        "section", "set_option maxRecDepth 65536", "set_option maxHeartbeats 4000000",
        f"def {code} : Array Nat := #{words(raw[:4*offsets[0]])}",
        f"def {target} : FieldWindows.Targets := ⟨{start},{prefix},{stubs['_memcpy']},{stubs['_memmove']}⟩",
        f"theorem fieldCert{start} : FieldWindows.certificate {code} {target} = true := by",
        f'  first | decide +kernel | fail "field cursor provenance rejected for {code}"',
        f"theorem {label} (a : FieldWindows.Args) (s : FieldWindows.At)",
        f"    (r : FieldWindows.Run {code} {target} a s) : ∀ n, s ≠ .fault n :=",
        f"  FieldWindows.fromEntry fieldCert{start} r",
        "end",
    ]
    return lines, [dict(caller=caller, source_sites=[sites[p] for p in sorted(sites)],
                        diagnostic_pcs=sorted(sites), theorem=label,
                        domain="All Usize capacity, cursor and child-end values and all W3 layout values "
                               "with a live writable slice descriptor. Covers every prefix-width and "
                               "reverse-copy iteration. All alias routes and both outcomes of each returning "
                               "prefix call are included, with the Darwin callee-saved register convention.")]
