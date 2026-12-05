"""Decode checked header writes and derive the source's first failing destination or source byte."""
from faults.remaining import fingerprint, name
from flow import words
from macho import require


def proof(image, core, entries, addresses, stubs):
    funcs = {name(core["fns"][fid]): (pc, fid) for pc, fid in entries.items()}
    start, header_id = funcs["frame::write_header"]
    require(fingerprint(core,core["fns"][header_id]) == "16fe58d5a308c9bfd0bd0ac6a579b5ddcef17d99d2c85af3068fa76813f9c282",
            "changed checked header Core")
    by_site = {site: pc for pc,site in addresses[start].items()}
    indexes = [22,21,42,28,32]
    sites = [f"frame::write_header#s{index}.bounds.1" for index in indexes]
    targets = [by_site[site] for site in sites]
    first = min(addresses[start])
    raw = image._function_bytes(start)
    require(len(addresses[start]) == 11 and first == start+152*4 and len(raw)==152*4+11*40,
            "unexpected header fault extent")
    writer, word_id = funcs["frame::write_word"]
    ((word_fault,word_site),) = addresses[writer].items()
    require(word_site == "frame::write_word#s4.bounds.1", "changed linked header word fault")
    args = f"headerWriteBody {start} {writer} {stubs['_bzero']} " + " ".join(str((pc-start)//4) for pc in targets)
    word = f"frameWordGuard true {writer} {words(image.read(writer,word_fault-writer))}"
    return [
        f"def headerWriteBody : Array Nat := #{words(raw[:first-start])}",
        f"theorem headerWriteCode : HeaderWriteFaults.certificate {args} = true := by",
        '  first | decide +kernel | fail "header schema copy, metadata or padding guard rejected"',
        "theorem headerFromEntry (len input start : Word) (direct sv pv : Bool) :",
        f"    (if HeaderWriteFaults.certificate {args} && ({word}).isSome then",
        "      some (HeaderWriteFaults.machine len input start direct sv pv) else none) =",
        "      some (HeaderWriteFaults.source len.toNat input.toNat start.toNat) := by",
        f"  rw [headerWriteCode,decodeFrameWord{word_id}]",
        "  exact congrArg some (HeaderWriteFaults.machineSource _ _ _ _ _ _)",
    ], [dict(caller="frame::write_header",source_sites=sites,diagnostic_pcs=targets,theorem="headerFromEntry",
             domain="All ABI-valid output and schema slice lengths and padding extents. The fast schema "
                    "read, vector prefixes, sequential destination/source checks, linked word writer, "
                    "Darwin zero fill and final scalar loop select the source's first failing operation.")]
