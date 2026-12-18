#!/usr/bin/env python3
"""Require a specific Lean failure for each shared-memory mutation.

Use a trusted local rebuild. The archive supplies comparison bytes only.
Each input ends at the theorem under test to avoid cascading diagnostics.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

if __package__:
    from . import bridge_verify as audit, caller_archive
else:
    import bridge_verify as audit
    import caller_archive

require = audit.require
EDITS = (
    ("BridgeStore", "sequential", "discard payload store",
     "let data := putBytes m (address ptr i (wide c)) r c",
     "let _ := putBytes m (address ptr i (wide c)) r c\n      let data := m",
     "Tactic `rewrite` failed", "write64 (writePrefix (paint m v b r c)"),
    ("BridgeStore", "sequential", "address by capacity instead of pointer",
     "let data := putBytes m (address ptr i (wide c)) r c",
     "let _ := ptr\n      let data := putBytes m (address cap i (wide c)) r c",
     "Tactic `rewrite` failed", "address (BitVec.ofNat 64 (v c).cap) (BitVec.ofNat 64 (v c).len)"),
    ("BridgeStore", "sequential", "skip first free slot",
     "address ptr i (wide c)", "address ptr (i+1) (wide c)",
     "Tactic `rewrite` failed", "address (b c) (BitVec.ofNat 64 (v c).len + 1)"),
    ("BridgeStore", "sequential", "reject the last free slot",
     "if i = cap then none", "if i = cap then none\n    else if i + 1 = cap then none",
     "Type mismatch", "(v c).len + 1 = BitVec.ofNat 64 (v c).cap then none"),
    ("BridgeStore", "sequential", "retain previous length",
     "(24*c + 16)) (i+1)", "(24*c + 16)) i",
     "Type mismatch", "offset p (24 * c + 16)) (BitVec.ofNat 64 (v c).len))"),
    ("BridgeStore", "sequential", "overwrite pointer with length",
     "(24*c + 16)) (i+1)", "(24*c + 8)) (i+1)",
     "Type mismatch", "offset p (24 * c + 8)) (BitVec.ofNat 64 (v c).len + 1)"),
    ("BridgeLayout", "Layout.transfer", "grow capacity after reservation",
     "(w c).cap = (v c).cap", "(w c).cap = (v c).cap + 1",
     "Type mismatch", "((v c).cap + 1) * stride"),
    ("BridgeLayout", "Layout.mirrors", "permit one more private stack byte",
     "q.toNat < sp.toNat - 304", "q.toNat < sp.toNat - 305",
     "omega could not prove the goal", "(BitVec.toNat sp - 304)"),
    ("BridgeView", "slots", "stack the fee pointer",
     "Bytes.descriptorAddr (call a) 7", "Bytes.descriptorAddr (call a) 6",
     "Application type mismatch", "some (Bytes.descriptorAddr (call (delivered z m b)) 6)"),
    ("BridgeView", "isolated", "allow one row beyond capacity",
     "rows.length ≤ (v i).cap", "rows.length ≤ (v i).cap + 1",
     "omega could not prove the goal", "((v c).cap + 1) * ↑(stride (ColumnMemory.wide c))"),
    ("BridgeCall", "destinations", "replace batch call with write to X21",
     "Boundary.Image.adapter.all Preserve.safeWord", "(Boundary.Image.adapter.set 71 0xaa0003f5).all Preserve.safeWord",
     "Tactic `rfl` failed", "(Boundary.Image.adapter.set 71 2852127733).all Preserve.safeWord = true"),
    ("BridgeCall", "saved", "clear caller seed",
     "Returning.regs y (stack y)", "Returning.regs (fun j => if j = 21 then 0 else y j) (stack y)",
     "unsolved goals", "⊢ (if r = 21 then 0 else y r) = y r"),
    ("BridgeCall", "footprint", "omit the lowest spill byte",
     "(y 31).toNat - 304", "(y 31).toNat - 303",
     "omega could not prove the goal", "(BitVec.toNat (y 31) - 303)"),
    ("BridgeCall", "invoke", "read the ledger before writeback",
     "RecordMemory.Represents post (y 0) out.totals", "RecordMemory.Represents m (y 0) out.totals",
     "Application type mismatch", "RecordMemory.Represents m (y 0) out.totals"),
    ("BridgeInit", "matched", "seed uses length argument",
     "move 21 0", "move 21 1",
     "Tactic `decide` proved that the proposition", "List.take 16 Boundary.Image.caller = assemble"),
    ("BridgeInit", "registers", "load result pointer as input length",
     "| 25 => x 1", "| 25 => x 8", "Application type mismatch", "bank x 25 = x 1"),
    ("BridgeInit", "stack", "reserve sixteen fewer stack bytes",
     "1072 ≤ (x 31).toNat", "1056 ≤ (x 31).toNat",
     "omega could not prove the goal", "(BitVec.toNat (x 31)) / 16"),
    ("BridgeInit", "saved", "reload below save bank",
     "read64 (start x m) (offset (sp x) (672 + 8*i))",
     "read64 (start x m) (offset (sp x) (664 + 8*i))",
     "Tactic `rewrite` failed", "offset (offset (sp x) (664 + 8 * i)) j"),
    ("BridgeInit", "kept", "omit final ledger byte after reservation",
     "(totalsArea (record (sp x))).contains q", "(Region.mk (record (sp x)) 95).contains q",
     "'change' tactic failed", "size := 95"),
    ("BridgeEdges", "matched", "shift unwinder stub",
     "| .resumeUnwind => 0x10003e3f0", "| .resumeUnwind => 0x10003e3f4",
     "Tactic `decide` proved that the proposition", "List.drop 248 caller = assemble"),
    ("BridgeEdges", "branches", "skip reservation error payload",
     "cond 24 270 0", "cond 24 271 0", "Tactic `decide` proved that the proposition", "cond 24 271 0"),
    ("BridgeEdges", "branches", "accept a count mismatch",
     "cond 227 254 1", "cond 227 254 0", "Tactic `decide` proved that the proposition", "cond 227 254 0"),
    ("BridgeEdges", "flag", "test capacity plus two",
     "x8 + 1 = 0 then 270", "x8 + 2 = 0 then 270", "Type mismatch", "x8 + 2#64 = 0#64"),
    ("BridgeEdges", "timed", "accept a short count",
     "x28.toNat ≠ x25.toNat", "x28.toNat > x25.toNat", "unsolved goals", "o.accepted ≤ len ↔ o.accepted = len"),
    ("BridgeTuple", "marshaling", "reverse scheduled limbs",
     "pair false 10 9 20 0", "pair false 9 10 20 0",
     "Tactic `decide` proved that the proposition", "List.take 12 (List.drop 228 Boundary.Image.caller) = moves"),
    ("BridgeTuple", "pack", "replace preserved stack pointer with link",
     "u 31 = y 31", "u 31 = y 30", "Application type mismatch", "loaded y s 31 = y 30"),
    ("BridgeExit", "matched", "pop 80 bytes instead of 96",
     "pop 28 27 96", "pop 28 27 80",
     "Tactic `decide` proved that the proposition", "List.take 8 (List.drop 240 Boundary.Image.caller) = tail"),
    ("BridgeExit", "saves", "allow tuple to overlap final save",
     "(Region.mk (Init.sp x) 768).separate", "(Region.mk (Init.sp x) 760).separate",
     "'change' tactic failed", "size := 760 }.separate (totalsArea (x 8))"),
    ("BridgeExit", "restore", "return to saved frame pointer",
     "z.pc = x 30", "z.pc = x 29",
     "Application type mismatch", "pc := x (Init.saveReg 11), mem := m }.pc =\n    x 29"),
    ("BridgeReturn", "preserved", "treat ledger as cache",
     "k < 128 ∨ 224 ≤ k", "k < 129 ∨ 224 ≤ k", "omega could not prove the goal", "BitVec.toNat"),
    ("BridgeBank", "addresses", "misplace absolute frame pointer",
     "| 24 | 29 => sp + g.x i", "| 24 => sp + g.x i\n  | 29 => g.x i", "'change' tactic failed", "g.x 29"),
    ("BridgeLoop", "completed", "return a stale count",
     "return (⟨ledger,k,code⟩,m)", "return (⟨ledger,k+1,code⟩,m)", "Tactic `rfl` failed", "accepted := k + 1"),
    ("BridgeRetry", "again", "accept first refused row on retry",
     "some (⟨o.totals,0,o.code⟩,z)", "some (⟨o.totals,1,o.code⟩,z)",
     "Application type mismatch", "accepted := 1"),
    ("BridgeRetry", "again", "advance seed beyond the committed prefix",
     "Refill.endSeed o.accepted seed", "Refill.endSeed (o.accepted+1) seed",
     "Application type mismatch", "Refill.endSeed (o.accepted + 1) seed"),
    ("BridgeNormal", "opened", "permit a null first column on success",
     "nonnull : b 0 ≠ 0", "nonnull : b 0 = 0", "Application type mismatch", "b 0 ≠ 0"),
    ("BridgeProgram", "path", "allow a refusal to pass the timed check",
     "↔ o.code = 0", "↔ o.code = 1", "Application type mismatch", "code = 1"),
)


def exercise(build, lean_bin, jobs=1, *, edits=None, prints=None):
    if edits is None:
        edits = EDITS
    if prints is None:
        prints = audit.PRINTS
    env = dict(os.environ, LEAN_PATH=str(build.resolve()))
    lean = lean_bin.resolve() / "lean"

    def check(edit):
        module, theorem, label, original, replacement, diagnostic, goal = edit
        name = module + ".lean"
        data = (build / name).read_bytes()
        require(data == (audit.HERE / name).read_bytes(), "changed local proof " + module)
        ns, printed = prints[module]
        require(theorem in printed.split(), "unreported theorem " + theorem)
        source = data.decode()
        marker = "\ntheorem " + theorem + " "
        start = source.index(marker) + 1
        prefix = source[:source.index("\n\n", start)]
        require(prefix.count(original) == 1, "missing or ambiguous edit " + label)
        altered = prefix.replace(original, replacement)
        first = altered.count("\n", 0, altered.index(marker) + 1) + 1
        last = len(altered.splitlines())
        with TemporaryDirectory(prefix="bridge-control-") as tmp:
            (Path(tmp) / name).write_text(altered + "\nend NiuePay." + ns + "\n")
            proc = subprocess.run([lean, "-j1", "-s65536", "--json", "-DautoImplicit=false",
                                   "-DwarningAsError=true", name], cwd=tmp, env=env,
                                  text=True, capture_output=True)
        errors = [json.loads(line) for line in proc.stdout.splitlines()]
        require(proc.returncode == 1 and not proc.stderr and len(errors) == 1 and
                errors[0]["severity"] == "error" and errors[0]["fileName"] == name and
                first <= errors[0]["pos"]["line"] <= errors[0]["endPos"]["line"] <= last and
                errors[0]["data"].startswith(diagnostic) and goal in errors[0]["data"],
                f"expected {label} to fail {theorem}: {(proc.stderr + proc.stdout)[:800]}")
        return label

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        return list(pool.map(check, edits))


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for key in ("archive", "rebuilt", "lean-bin"):
        p.add_argument("--" + key, type=Path, required=True)
    p.add_argument("--jobs", type=int, choices=range(1, 5), default=2)
    args = p.parse_args()
    caller_archive.compare_proofs(args.archive / "proof", args.rebuilt)
    print(json.dumps({"lean_changes": exercise(args.rebuilt, args.lean_bin, args.jobs)}, indent=2))
