"""Prove that none of the five checked scalar UTF diagnostics is reachable from the selected entry."""
from faults.remaining import fingerprint, name
from flow import words
from macho import require


def proof(image, core, entries, addresses, stubs):
    start, fn = next((pc,core["fns"][fid]) for pc,fid in entries.items()
                     if name(core["fns"][fid]) == "simdutf8::valid_utf8")
    require(fingerprint(core,fn) == "7f15e59bc50917f1cfb62aa169869fe38bca1df901c465b913d618b30d152242",
            "changed checked UTF scalar Core")
    faults = sorted(addresses[start].items())
    sites = ["simdutf8::valid_utf8#s" + site for site in
             ["80.bounds.1","11.bounds.1","18.overflow.1","44.bounds.1","77.overflow.1"]]
    require([site for _,site in faults] == sites and
            [pc-start for pc,_ in faults] == [4*(271+10*i) for i in range(5)],
            "changed checked UTF scalar diagnostics")
    raw = image._function_bytes(start)
    require(len(raw) == 321*4, "unexpected checked UTF function extent")
    args = f"utfEntryBody {start} {stubs['_memcpy']}"
    return [
        f"def utfEntryBody : Array Nat := #{words(raw[:271*4])}",
        f"theorem utfEntryCode : UtfEntryFaults.certificate {args} = true := by",
        '  first | decide +kernel | fail "checked UTF entry control closure rejected"',
        "theorem utfFromEntry (start stop len : Word) (pc : Nat)",
        f"    (trace : UtfEntryFaults.Reach {args} start stop len pc) :",
        f"    (if UtfEntryFaults.certificate {args} then pc < 271 else False) := by",
        "  rw [utfEntryCode,if_pos rfl]",
        "  exact UtfEntryFaults.noDiagnostic utfEntryCode trace",
    ], [dict(caller="simdutf8::valid_utf8", source_sites=sites, diagnostic_pcs=[pc for pc,_ in faults], theorem="utfFromEntry",
             domain="Every finite control trace for arbitrary 64-bit ABI lengths, ranges and bytes. "
                    "The original input bounds are checked again before the scalar fallback. "
                    "Every branch of the optimized region stays in that region or returns; its only call targets memcpy.")]
