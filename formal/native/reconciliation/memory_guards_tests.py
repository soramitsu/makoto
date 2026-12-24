"""Challenge the memory reader after authenticating the actual Sail and C bodies."""
import argparse
from itertools import product
from pathlib import Path

if __package__:
    from . import memory_single as mem
    from .memory_calls_tests import expect
    from .memory_controls import changed
else:
    import memory_single as mem
    from memory_calls_tests import expect
    from memory_controls import changed

ms = mem.ms


def challenge_inputs(pairs, rows):
    def both(label, tag, args, sail, c, reason, *, after=None):
        pair = tuple(changed(text, *edit) for text, edit in zip(pairs[tag], (sail, c), strict=True))
        if after:
            pair = tuple(changed(text, marker, marker+" "+call)
                         for text, marker, call in zip(pair, after, (sail[0], c[0]), strict=True))
        # The changed pair must still agree, including event arguments. Only
        # the additional check against the original decoder request fails.
        ms.execution.compare(pair, ms.NAMES[tag], args)
        expect(label, reason, lambda: ms.project(tag, pair, args))

    load = next(a for a, _, _ in rows[20] if a[1] == 139 and a[2] != 31)
    sp = next(a for a, _, _ in rows[20] if a[2] == 31)
    both("inverted privilege", 20, load,
         ("PSTATE.EL != EL0", "PSTATE.EL == EL0"), ("!= zEL0", "== zEL0"),
         "requested CreateAccDescGPR argument 2")
    both("reversed tag check", 20, load,
         ("privileged, tagchecked);", "privileged, not_bool(tagchecked));"),
         ("zprivileged, ztagchecked);", "zprivileged, not(ztagchecked));"),
         "requested CreateAccDescGPR argument 3")
    both("SIMD hint", 22, rows[22][0][0],
         ("ASIMD(memop, nontemporal,", "ASIMD(memop, true,"),
         ("ASIMD(zmemop, znontemporal,", "ASIMD(zmemop, true,"),
         "requested CreateAccDescASIMD argument 1")
    both("wrong load syndrome", 20, load,
         ("is_signed, t, regsize == 64, false)", "is_signed, t, regsize == 64, true)"),
         ("zgaz3225928, false)", "zgaz3225928, true)"), "requested AArch64_SetLSInstructionSyndrome argument 4")
    both("missing SP check", 20, sp, ("CheckSPAlignment()", "()"),
         ("zCheckSPAlignment(UNIT)", "UNIT"), "wrong input order at CheckSPAlignment")
    both("late FP check", 22, rows[22][0][0],
         ("CheckFPEnabled64();", ""), ("zCheckFPEnabled64(UNIT);", "UNIT;"),
         "wrong input order at CheckFPEnabled64", after=("nontemporal, tagchecked);", "znontemporal, ztagchecked);"))


def challenge_inner(helpers):
    def probe(label, c, store, residue, old, new, reason, *, enforced=True):
        name = "Mem_set__2" if store else "Mem_read__2"
        pair = list(helpers[name])
        pair[c] = changed(pair[c], old, new)
        case = mem.Case(helpers | {name: pair}, c, store, 16, False, True, residue,
                        False, True, False, enforced=enforced)
        expect(label, reason, case.program)

    probe("inverted Sail guard", False, False, 1,
          "not_bool(aligned) & AArch64", "aligned & AArch64", "missing fault check", enforced=False)
    probe("inverted C guard", True, True, 8, "not(zaligned)", "zaligned", "unexpected fault predicate")
    probe("descriptor class in place of record", False, True, 1,
          "AlignmentFault(accdesc)", "AlignmentFault(accdesc.acctype)", "wrong alignment fault descriptor")
    probe("different C abort address", True, False, 1,
          "zAArch64_Abort(zaddress,", "zAArch64_Abort(zaddress + UINT64_C(1),", "wrong alignment abort")
    probe("lost C fault record", True, True, 1,
          "zAArch64_Abort(zaddress, zghz313522)", "zAArch64_Abort(zaddress, zaccdesc)", "wrong alignment abort")
    probe("missing Sail abort", False, False, 1,
          "AArch64_Abort(address, AlignmentFault(accdesc))", "AlignmentFault(accdesc)", "missing fault check")


def challenge_profile(sources):
    def probe(name, c, old, new, reason):
        pair = list(sources[name])
        pair[c] = changed(pair[c], old, new)
        expect(name, reason, lambda: mem.check_profile(sources | {name: pair}))

    probe("NewAccDesc", False, "accdesc.acqsc = false", "accdesc.acqsc = true",
          "unexpected ordinary access descriptor")
    probe("CreateAccDescASIMD", True, "zNewAccDesc(zAccessType_ASIMD)", "zNewAccDesc(zAccessType_GPR)",
          "unexpected ordinary access descriptor")
    probe("CreateAccDescGPR", False, "accdesc.write = memop == MemOp_STORE",
          "accdesc.write = memop == MemOp_LOAD", "unexpected ordinary access descriptor")
    probe(mem.GET_A, True, ">> INT64_C(1)", ">> INT64_C(0)", "SCTLR_EL1.A")
    probe("AlignmentEnforced", False, "A == 0b1", "A == 0b0", "wrong ordinary alignment fault profile")
    probe(mem.FAULT, True, "zcbz32228 = false;", "zcbz32228 = true;", "wrong ordinary alignment fault profile")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for argument in ("archive", "sail", "snapshot"):
        p.add_argument("--"+argument, type=Path, required=True)
    args = p.parse_args()
    pairs, rows, helpers, _, _ = ms.inputs(args.archive, args.sail, args.snapshot)
    ms.generate(pairs, rows)
    challenge_inputs(pairs, rows)
    returned = aborted = 0
    for c, (_, width, joint), residue, lse, dev, rcpc, store in product(
            mem.BOOLS, mem.KINDS, range(16), mem.BOOLS, mem.BOOLS, mem.BOOLS, mem.BOOLS):
        for simd in mem.BOOLS if width == 8 else [width == 16 and not joint]:
            case = (helpers, c, store, width, simd, joint, residue, lse, dev, rcpc)
            actual = mem.Case(*case, enforced=True).program()
            if residue % (8 if joint else width):
                ms.check(actual is None, "missing abort")
                aborted += 1
            else:
                ms.check(actual == mem.Case(*case).program(), "changed aligned partition")
                returned += 1
    ms.check((aborted, returned) == (1824, 736), "wrong alignment census")
    print(f"Enforced alignment reached {aborted} aborts and preserved {returned} normal partitions.")
    challenge_inner(helpers)
    base = ms.read_regular(args.sail.parent/"v8_base.sail", 6 << 20, "missing base helpers")
    ms.check(ms.digest(base) == ms.sc.BASE, "changed base helpers")
    model = ms.sc.hidden_dispatch.model(args.snapshot)
    challenge_profile(mem.profile_sources(base.decode("ascii"), model, ms.sc.vector_hidden.boundaries(model)))
    print("Rejected six coordinated and twelve one-sided memory edits.")


if __name__ == "__main__":
    main()
