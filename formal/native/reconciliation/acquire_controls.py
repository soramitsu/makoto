#!/usr/bin/env python3
"""Mutate linked operands, helper outputs and caller edges in a trusted build."""
import argparse
import json
from pathlib import Path

if __package__:
    from . import acquire_verify as audit, bridge_controls, lifetime_controls
else:
    import acquire_verify as audit
    import bridge_controls
    import lifetime_controls

EDITS = (
    ("AcquireHeap", "Contract.space", "permit a wrapped one-past pointer",
     "(b c).toNat + n * width c < 2^64", "(b c).toNat + n * width c ≤ 2^64",
     "Type mismatch", "h.fits c hc"),
    ("AcquireHeap", "Contract.space", "allow unaligned wide column storage",
     "(b c).toNat % width c = 0", "(b c).toNat % 1 = 0",
     "Type mismatch", "h.aligned c hc"),
    ("AcquireHeap", "Contract.space", "permit overlap at the final byte",
     "(Region.mk (b c) (n * width c)).separate", "(Region.mk (b c) (n * width c - 1)).separate",
     "Type mismatch", "h.apart c hc d hd ne"),
    ("AcquireHeap", "Contract.away", "reserve one stack byte too few for the batch",
     "≤ (x 31).toNat - 1200", "≤ (x 31).toNat - 1071",
     "omega could not prove the goal", "BitVec.toNat (x 31)"),
    ("AcquireHeap", "mirrors", "assume every fresh payload byte is absent",
     "Pusher.Mirrors m (vectors n k b m)", "Pusher.Mirrors (fun _ => none) (vectors n k b m)",
     "unsolved goals", "none = m q"),
    ("AcquireCopy", "matched", "reload Q0 bytes into Q1",
     "ldur 1 (24+k)", "ldur 1 (8+k)",
     "Tactic `decide` proved that the proposition", "copyWords = List.flatMap group"),
    ("AcquireCopy", "matched", "write the header pair through X1",
     "k/16*32768 + 1024", "k/16*32768 + 1024 + 32",
     "Tactic `decide` proved that the proposition", "copyWords = List.flatMap group"),
    ("AcquireCopy", "decoded", "interpret pair offsets in eight-byte units",
     "c / 32768 % 128 * 16", "c / 32768 % 128 * 8",
     "Tactic `decide` proved that the proposition", "decode copyWords = some order"),
    ("AcquireCopy", "matched", "shift the first header load by eight bytes",
     "ldur 0 (8+k)", "ldur 0 (16+k)",
     "Tactic `decide` proved that the proposition", "copyWords = List.flatMap group"),
    ("AcquireCopy", "untouched", "claim the last written byte is preserved",
     "dst.toNat + 192 ≤ q.toNat) :", "dst.toNat + 191 ≤ q.toNat) :",
     "Application type mismatch", "BitVec.toNat dst + 191 ≤ BitVec.toNat q"),
    ("AcquireCopy", "copied", "accept a misaligned result header",
     "aligned : dst.toNat % 8 = 0", "aligned : dst.toNat % 4 = 0",
     "Application type mismatch", "BitVec.toNat dst % 8 = 0"),
    ("AcquireImage", "matched", "shift scratch allocation result above FP minus 72",
     "subI 0 29 72,mov 3 1", "subI 0 29 64,mov 3 1",
     "Tactic `decide` proved that the proposition", "scratchWords = scratch"),
    ("AcquireImage", "matched", "direct count growth back to try_reserve_exact",
     "bl reserveBase 24 growBase", "bl reserveBase 24 reserveBase",
     "Tactic `decide` proved that the proposition", "reserveWords = reserve"),
    ("AcquireImage", "matched", "use byte alignment for the count column",
     "imm 3 (width 4)", "imm 3 (width 0)",
     "Tactic `decide` proved that the proposition", "reserveWords = reserve"),
    ("AcquireImage", "branches", "skip cleanup on the final reservation error",
     "(170,40)", "(170,154)",
     "Tactic `decide` proved that the proposition", "(170, 154)"),
    ("AcquireImageInit", "schedule", "supply X8 for wide empty pointers",
     "| 9 => s.x9", "| 9 => s.x8",
     "Tactic `decide` proved that the proposition", "some (plan 8)"),
    ("AcquireImageInit", "schedule", "reverse each initialized register pair",
     "[(d,a),(d+8,b)]", "[(d,b),(d+8,a)]",
     "Tactic `decide` proved that the proposition", "some (plan 8)"),
    ("AcquireReturn", "refused", "publish the wrong error size",
     "reload z = some (-1,alignedWord k,request (requested x) k)",
     "reload z = some (-1,alignedWord k,request (requested x) 0)",
     "Application type mismatch", "request (requested x) 0"),
    ("AcquireReturn", "refused", "expect a failed reservation to continue",
     "z.mem (z.regs 31) = some 270", "z.mem (z.regs 31) = some 25",
     "Application type mismatch", "some 25"),
    ("AcquireSuccess", "ready", "send a successful reservation to panic",
     "z.mem (z.regs 31) = some 25", "z.mem (z.regs 31) = some 270",
     "Type mismatch", "some 270"),
    ("AcquireSuccess", "skipped", "expose capacity on empty input",
     "vectors 0 0 b z.mem", "vectors 1 1 b z.mem", "Type mismatch", "vectors 1 1 b"),
    ("AcquireLoop", "succeeded", "reuse the old header after a successful attempt",
     "Grid z (cells x) n (k+1) b", "Grid z (cells x) n k b", "Application type mismatch", "k + 1"),
    ("AcquireLoop", "successPrefix", "drop the last successful allocation",
     "(ok : ∀ i, i < k → b i ≠ 0)", "(ok : ∀ i, i+1 < k → b i ≠ 0)",
     "omega could not prove the goal", "counterexample"),
    ("AcquireFrame", "linked", "shift the scratch stack by one register pair",
     "localRegs x slide 31 = incoming x slide 31 - 288", "localRegs x slide 31 = incoming x slide 31 - 272",
     "Application type mismatch", "272"),
    ("AcquireFrame", "Room.buffer", "overlap grow result with first save byte",
     "offset (home x) 200", "offset (home x) 201",
     "omega could not prove the goal", "counterexample"),
    ("AcquireDispatch", "unpacks", "discard the high error word for count",
     "some (x0,hi)", "some (x0,lo)", "Tactic `rfl` failed", "unpack 4"),
    ("AcquireEntry", "caller", "select the larger of input and limit",
     "0x9a883021", "0x9a882021", "Tactic `decide` proved that the proposition", "Boundary.Image.caller"),
    ("AcquireGrow", "assembled", "redirect the allocator call",
     "0x10003e51c", "0x10003e520", "Tactic `decide` proved that the proposition", "finishWords"),
    ("AcquireGrowResult", "emitted", "reverse payload and allocation size",
     "then (1,align,bytes)", "then (1,bytes,align)", "Tactic `rfl` failed", "bytes, align"),
    ("AcquireGrowResult", "readback", "read error length from the tag",
     "let bytes ← read64 m (offset p 16)", "let bytes ← read64 m (offset p 0)",
     "Tactic `rewrite` failed", "offset p 16"),
    ("AcquireProgram", "decline", "enter the batch loop after a failed reservation",
     "if edge = 25 then timed", "if edge = 270 then timed",
     "Tactic `rfl` failed", "timed x z.mem"),
)


def mutations(build, lean_bin, jobs):
    audit.require(len({edit[2] for edit in EDITS}) == len(EDITS), "repeated control")
    return bridge_controls.exercise(build, lean_bin, jobs, edits=EDITS, prints=audit.PRINTS)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for key in ("lifetime", "observed", "rebuilt", "lean-bin"):
        p.add_argument("--" + key, type=Path, required=True)
    p.add_argument("--jobs", type=int, choices=range(1, 5), default=3)
    args = p.parse_args()
    audit.previous.separate_rebuild(args.lifetime, args.rebuilt)
    audit.check(args.lifetime, args.observed, args.rebuilt)
    print(json.dumps({"lean": mutations(args.rebuilt, args.lean_bin, args.jobs),
                      "logs": lifetime_controls.dependency_controls(args.rebuilt)}, indent=2))
