"""Lift the checked CRC span entry and relate its diagnostic to the first out-of-bounds byte."""
from faults.remaining import fingerprint, name
from flow import words
from macho import require


def proof(image, core, entries, addresses):
    start, fn = next((start, core["fns"][index]) for start, index in entries.items()
                     if name(core["fns"][index]) == "frame::crc64_xz")
    require(fingerprint(core, fn) == "1b453af832a262eba69894e1d23593c73f4c1d64925f6d952c5a398bcee914ba",
            "changed checked CRC loop Core")
    ((dest, site),) = addresses[start].items()
    require(site == "frame::crc64_xz#s6.bounds.1", "changed CRC bounds diagnostic")
    raw = image._function_bytes(start)
    require(dest == start + 38*4 and dest + 40 == start + len(raw), "unexpected CRC guard extent")
    helper = image.address("_mk_crc64_xz_copy")
    code = words(raw[:dest-start])
    args = f"crcBody {start} {(dest-start)//4} {helper}"
    return [
        f"def crcBody : Array Nat := #{code}",
        f"theorem crcGuardCertified : CrcWindow.certified {args} = true := by",
        '  first | decide +kernel | fail "CRC entry dispatch rejected"',
        "theorem crcFirstIndex (start stop len : Word) :",
        f"    (if CrcWindow.certified {args} then some (CrcWindow.dispatch start stop len) else none) =",
        "      some .bounds ↔",
        "    ∃ i, start.toNat ≤ i ∧ i < stop.toNat ∧ len.toNat ≤ i ∧",
        "      ∀ j, start.toNat ≤ j → j < i → j < len.toNat := by",
        "  simp only [crcGuardCertified, if_true, Option.some.injEq]",
        "  exact CrcWindow.firstFault start stop len",
    ], [dict(caller="frame::crc64_xz", source_sites=[site], diagnostic_pcs=[dest], theorem="crcFirstIndex",
             domain="Arbitrary ABI-valid byte-slice descriptor and unsigned 64-bit start, end and length. "
                    "Empty ranges return immediately. Nonempty in-bounds ranges tail-call the linked checksum helper. "
                    "The bounds diagnostic corresponds to the source loop's first invalid access.") ]
