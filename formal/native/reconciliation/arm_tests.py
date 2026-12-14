"""Structural rejections and semantic counterexamples on changed ARM64 instructions."""
import struct

if __package__:
    from . import arm
else:
    import arm


def module(raw):
    def change(pc, replacement):
        buf = bytearray(raw)
        arm.require(struct.unpack_from("<I", raw, 4*pc)[0] != replacement, "no-op mutation")
        struct.pack_into("<I", buf, 4*pc, replacement)
        return bytes(buf)

    rejected = []
    # Witness actual failures in the independent interpreter as well as
    # checking the static diagnostic from the symbolic lifter. A failure at
    # the loop head needs an input which gets that far.
    faults = {
        "reserved register": "good zero", "load before frame": "good zero",
        "overwrite caller": "good zero", "uninitialized spill": "good zero",
        "wrong stride": "good 0 zero maint", "wrong row": "good 0 zero maint",
        "unmodelled call": "good 0 zero pay", "unexpected cycle": "good 0 zero pay",
        "write to column": "good 0 zero maint", "duplicate store": "good 0 zero maint",
        "aliased destinations": "bad zero", "wrong LR": "bad zero", "unknown return": "bad zero",
    }
    cases = []
    for name, pc, replacement, reason in [
        ("truncated", None, None, "function extent"),
        ("reserved register", 7, 0xaa0103f2, "reserved"),
        ("load before frame", 0, 0xf94003fe, "stack read"),
        ("overwrite caller", 6, 0xa9077bfd, "outside private"),
        ("uninitialized spill", 42, 0xa9013bf4, "frame or totals"),
        ("wrong stride", 61, 0x3876685b, "column width"),
        ("wrong row", 61, 0xf877785b, "row address"),
        ("wrong descriptor", 45, 0xf9400062, "pointer"),
        ("unmodelled call", 54, 0x94000000, "unsupported instruction"),
        ("unexpected cycle", 54, 0x14000000, "unbounded path"),
        ("external jump", 53, 0x14000100, "outside function"),
        ("stale flags", 83, 0x54000080, "stale flags"),
        ("write to column", 158, 0xa9005433, "caller write"),
        ("duplicate store", 159, 0xa9002c10, "caller write"),
        ("aliased destinations", 166, 0xa94677fd, "overlapping LDP"),
        ("wrong LR", 166, 0xa94677fe, "restore"),
        ("unknown return", 173, 0xd65f0380, "unsupported instruction"),
    ]:
        try:
            arm.lift(raw[:-4] if pc is None else change(pc, replacement))
        except ValueError as exc:
            if reason not in str(exc):
                raise ValueError(f"{name}: unexpected rejection {exc}") from exc
            rejected.append(name)
            if name in faults:
                args = faults[name]
                run = "iterationRun" if " 0 " in args else "entryRun"
                cases.append(f"example : {run} (image.set {pc} {replacement:#x}) {args} = none := by rfl")
        else:
            raise ValueError("structural change accepted: " + name)

    # Keep every semantic mutation decodable with complete path coverage. Prove
    # an actual disagreeing input against the *same* source specification.
    code = """import Execution
namespace NiuePay.Batch
open NiuePay.A64
deriving instance DecidableEq for Totals, Outcome, Exit
private def good : Lengths := ⟨1, 1, 1, 1, 1, 1, 1, 1⟩
private def bad : Lengths := { good with flags := 0 }
private def two : Lengths := ⟨2, 2, 2, 2, 2, 2, 2, 2⟩
private def zero : Totals := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
private def maint : Row := ⟨0, 1, 0, 1, 0, 0, 0, 4⟩
private def pay : Row := ⟨1, 1, 1, 0, 1, 1, 1, 11⟩
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false
"""
    code += "\n".join(cases) + "\n"
    controls = []
    for name, pc, replacement, args in [
        ("malformedCode", 10, 0x528000c1, "bad zero"),
        ("maintenanceFlag", 78, 0x36180994, "good 0 zero maint"),
        ("overflowConservation", 66, 0xeb1e037f, "good 0 zero { maint with s := 0, c := top }"),
        ("waivedRollback", 177, 0xd2800014, "good 0 { zero with wh := top, wl := top } maint"),
        ("paymentCount", 56, 0x9100066c, "good 0 { zero with p := 2 } pay"),
        ("assessedCount", 114, 0xeb0e01df, "good 0 zero { pay with ac := 2 }"),
        ("wrongLowWord", 101, 0x8b0f036f, "good 0 zero maint"),
        ("carryHigh", 86, 0x9100057c, "good 0 { zero with sh := 3, sl := top } maint"),
        ("nextIndex", 106, 0x910006f6, "two 0 zero maint"),
        ("unknownKind", 151, 0x528000a1, "good 0 zero { maint with k := 2 }"),
        ("paymentRollback", 174, 0xaa0c03f7, "good 0 { zero with p := 1, ph := top, pl := top } pay"),
    ]:
        start, advance, _ = arm.lift(change(pc, replacement))
        if pc < arm.HEAD and pc != 56:
            params, tree, ref = "(n : Lengths) (t : Totals)", start, "referenceEntry"
        else:
            params = "(n : Lengths) (i : Word) (t : Totals) (r : Row)"
            tree, ref = advance, "referenceIteration step"
        run = "entryRun" if tree == start else "iterationRun"
        code += f"""
private def changed_{name} {params} : Exit Totals :=
  {tree}
theorem execute_{name} :
    {run} (image.set {pc} {replacement:#x}) {args} = some (changed_{name} {args}) := by rfl
theorem reject_{name} : changed_{name} {args} ≠ {ref} {args} := by decide +kernel
"""
        controls.append(name)
    arm.require(len(cases) == len(faults), "missing execution control")
    return code + "end NiuePay.Batch\n", {"structural": rejected, "semantic": controls,
                                          "machine_faults": list(faults),
                                          "machine_counterexamples": controls}
