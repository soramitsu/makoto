"""Bind the checked literal formatter's reserve, alias dispatch and CRC marker and digit checks to its source."""
from faults.remaining import REVIEWED, fingerprint, name
from flow import signed, words
from macho import require


def closure(body, decisions):
    """Propose a PC invariant. Lean decodes both successors and checks every proposed set."""
    seen = set()
    todo = [0]
    while todo:
        pc = todo.pop()
        if pc in seen or not 0 <= pc < len(body):
            continue
        seen.add(pc)
        w = body[pc]
        if w == 0xd65f03c0:
            continue
        if w >> 26 == 5:
            todo.append(pc + signed(w % (1 << 26), 26))
        elif w & 0xff000010 == 0x54000000 or w & 0x7e000000 == 0x34000000:
            condition = decisions.get(pc)
            if condition is not True:
                todo.append(pc + 1)
            if condition is not False:
                todo.append(pc + signed((w >> 5) % (1 << 19), 19))
        else:
            todo.append(pc + 1)
    return sorted(seen)


def proof(image, core, entries, addresses, stubs):
    funcs = {name(core["fns"][fid]): (entry, fid) for entry, fid in entries.items()}
    public, fid = funcs["literal::format"]
    require(fingerprint(core,core["fns"][fid]) == REVIEWED["literal::format"], "changed literal formatter Core")
    private = image.address(f"_mk_reuse_fn{fid}")
    raw = image._function_bytes(private)
    faults = sorted(addresses[private].items())
    indexes = [241,251,261,271]
    sites = ["literal::format#s"+value for value in ("72.bounds.1","56.bounds.1","36.overflow.1","65.bounds.1")]
    targets = [private + i*4 for i in indexes]
    require(faults == list(zip(targets,sites)) and len(raw) == 281*4, "changed literal formatter diagnostics")
    body = words(raw[:241*4])
    utf, crc = funcs["simdutf8::valid_utf8"][0], funcs["literal::prefix_crc"][0]
    args = f"{public} {private} {utf} {crc} {stubs['_memcpy']} {stubs['_memmove']}"
    cert = f"FormatFaults.certificate formatterPublic formatterBody {args}"
    lines = [
        f"def formatterPublic : Array Nat := #{words(image._function_bytes(public))}",
        f"def formatterBody : Array Nat := #{body}",
        f"theorem formatterCode : {cert} = true := by",
        '  first | decide +kernel | fail "checked literal formatter entry, cursor, dispatch or suffix rejected"',
    ]
    # Each change remains a valid instruction with a different data operand, condition or target.
    for pc, change in ((12, body[12] - 0x400), (61, body[61] ^ 1),
                       (139, body[139] ^ 1), (191, body[191] + 1), (224, body[224] + 0x400)):
        lines += [
            f"theorem formatterReject{pc} : FormatFaults.certificate formatterPublic "
            f"(formatterBody.set! {pc} {change}) {args} = false := by decide +kernel"
        ]
    modes = {".small": {13:True}, ".tagTooLong": {13:False,16:True}, ".bodyTooLong": {13:False,16:False,19:False}}
    for tag in (False,True):
        for text in (False,True):
            bits = {13:False,16:False,19:True,61:False,193:False,198:False,208:False,217:False,226:False}
            bits.update({65:True,76:True} if tag else {65:False,68:False,73:True})
            bits.update({130:True} if text else {130:False,134:False,139:True})
            modes[f".fits {str(tag).lower()} {str(text).lower()}"] = bits
    lines.append("def formatterNodes : FormatFaults.Mode → List Nat")
    for mode, decisions in modes.items():
        lines.append(f"  | {mode} => {closure(body,decisions)}")
    lines += [
        "theorem formatterClosed (m : FormatFaults.Mode) :",
        "    FormatFaults.closed formatterBody (formatterNodes m) m = true := by",
        "  cases m with",
        "  | small | tagTooLong | bodyTooLong => decide +kernel",
        "  | fits et eb => cases et <;> cases eb <;> decide +kernel",
        "theorem formatFromEntry (a : FormatFaults.Args) (abi : FormatFaults.valid a) (q : Nat)",
        f"    (site : q ∈ ({indexes} : List Nat)) :",
        f"    ¬(if {cert} then FormatFaults.Run formatterBody a q else True) := by",
        "  rw [formatterCode,if_pos rfl]",
        "  obtain ⟨m,h⟩ := FormatFaults.partition a abi",
        "  intro trace",
        "  have small := FormatFaults.within (formatterClosed m) h trace",
        "  change q < 241 at small",
        "  simp only [List.mem_cons,List.not_mem_nil,or_false] at site",
        "  omega",
    ]
    return lines, [dict(caller="literal::format",source_sites=sites,diagnostic_pcs=targets,theorem="formatFromEntry",
                        domain="All ABI-valid output, tag and body slices with disjoint mutable and shared loans, "
                               "all cache states and either UTF validation result. The initial six-byte reservation "
                               "bounds the end cursor, CRC marker and four hexadecimal digits. Nonoverlapping "
                               "positive inputs select memcpy before the body loop's scalar bounds check.") ]
