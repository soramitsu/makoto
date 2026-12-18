#!/usr/bin/env python3
"""Reject altered ownership, register and release claims in a trusted rebuild."""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

if __package__:
    from . import bridge_controls, caller_archive, lifetime_verify as audit
else:
    import bridge_controls
    import caller_archive
    import lifetime_verify as audit

EDITS = (
    ("LifetimeImage", "matched", "release length as pointer",
     "load 0 19 (24*c+8)", "load 0 19 (24*c+16)", "Tactic `decide` proved that the proposition", "words = assemble"),
    ("LifetimeImage", "matched", "link the final free",
     "jump 0x14000000 37", "jump 0x94000000 37", "Tactic `decide` proved that the proposition", "words = assemble"),
    ("LifetimeImage", "frames", "restore one word too early",
     "(words.drop 35).take 2", "(words.drop 34).take 2", "Tactic `decide` proved that the proposition", "List.drop 34 words"),
    ("LifetimeImage", "decoded", "skip the final restore pair",
     "let target := i+1", "let target := i+2", "Tactic `decide` proved that the proposition", "decode"),
    ("LifetimeImage", "calls", "return before the next capacity load",
     "slide + pc (8+4*c)", "slide + pc (7+4*c)", "Type mismatch", "pc (7 + 4 * c)"),
    ("LifetimeImage", "tail", "replace link register on tail transfer",
     "some (slide + 0x10003e4ec,lr)", "some (slide + 0x10003e4ec,lr+4)", "Tactic `rfl` failed", "lr + 4"),
    ("LifetimeStack", "entered", "retain original X19 instead of header",
     "if i = 19 then x 0", "if i = 19 then x 19",
     "Application type mismatch", "enter x 19 = x 0"),
    ("LifetimeStack", "position", "allow too little stack space",
     "room : 32 ≤ sp.toNat", "room : 31 ≤ sp.toNat",
     "Application type mismatch", "31 ≤ BitVec.toNat sp"),
    ("LifetimeStack", "outside", "preserve first save byte",
     "q.toNat < (x 31).toNat - 32", "q.toNat ≤ (x 31).toNat - 32",
     "omega could not prove the goal", "BitVec.toNat (x 31) - 32"),
    ("LifetimeStack", "saved", "exclude last LR byte from protection",
     "kept : ∀ k, k < 32", "kept : ∀ k, k < 31",
     "omega could not prove the goal", "8*b + c ≥ 31"),
    ("LifetimeStack", "reloaded", "change last pointer while restoring",
     "z 0 = y 0", "z 0 = y 1",
     "Application type mismatch", "(x 31) 0 =\n    y 1"),
    ("LifetimeFrame", "setup", "expect offset mode at first stack store",
     "pair 0xa9800000 a", "pair 0xa9000000 a",
     "Tactic `rfl` failed", "prologue (List.take 4 Image.words) x m"),
    ("LifetimeFrame", "exits", "start direct epilogue one word early",
     "Image.words.drop 38", "Image.words.drop 37",
     "Application type mismatch", "epilogue (List.take 2 (List.drop 37 Image.words)) y m = restore y m"),
    ("LifetimeFrame", "direct", "return via reloaded FP",
     "return ⟨z,z 30,m⟩", "return ⟨z,z 29,m⟩",
     "Tactic `rfl` failed", "pc := z 29, mem := m"),
    ("LifetimeExternal", "registers", "leave volatile registers unchanged",
     "else u.x i + 1", "else u.x i + 0",
     "Application type mismatch", "¬u.x i + 0 = u.x i"),
    ("LifetimeExternal", "pc", "require return via frame pointer",
     "(clobber sp u).pc = u.x 30", "(clobber sp u).pc = u.x 29",
     "Application type mismatch", "(clobber sp u).pc = u.x 29"),
    ("LifetimeExternal", "memory", "keep an initialized byte outside the stack",
     "| some _ => none", "| some b => some b",
     "unsolved goals", "case some"),
    ("LifetimeExternal", "effect", "shorten caller frame by a byte",
     "Effect sp u (clobber sp u)", "Effect sp u (clobber (sp - 1) u)",
     "Type mismatch", "(clobber (sp - 1) u).cpu.mem q = u.mem q"),
    ("LifetimeExternal", "adversary", "check null only on empty columns",
     "(v i).cap ≠ 0 → b i ≠ 0", "(v i).cap = 0 → b i ≠ 0",
     "Application type mismatch", "nonnull i hi live"),
    ("LifetimeExternal", "frame", "count first caller byte as a save",
     "(hk : k < 32)", "(hk : k < 33)",
     "Application type mismatch", "Stack.position room hk"),
    ("LifetimeExternal", "payload", "allow deallocator stack overlap with payload",
     "(layout : Bridge.Layout sp v b) (entry : u.x 31 = sp - 32", "(layout : Bridge.Layout sp v b) (entry : u.x 31 = sp - 320",
     "omega could not prove the goal", "(BitVec.toNat q)"),
    ("LifetimeStores", "encodings", "swap actual and expected count registers",
     "[str 28 224,strb 19 232,str 25 416", "[str 25 224,strb 19 232,str 28 416",
     "Tactic `decide` proved that the proposition", "str 25 224, strb 19 232, str 28 416"),
    ("LifetimeStores", "encodings", "overwrite status padding with a full word",
     "strb 19 232", "str 19 232",
     "Tactic `decide` proved that the proposition", "str 28 224, str 19 232"),
    ("LifetimeStores", "issued", "use SP instead of WZR for status",
     "if r = 31 then 0 else y r", "y r",
     "Tactic `rfl` failed", "issue y [str 28 224, strb 19 232, str 25 416, strb 31 424] m"),
    ("LifetimeStores", "readback", "read accepted count as refusal code",
     "post (offset (y 31) 232) = some (lane (y 19) 0)", "post (offset (y 31) 232) = some (lane (y 28) 0)",
     "Tactic `rfl` failed", "some (lane (y 28) 0)"),
    ("LifetimeStores", "comparison", "compare expected padding instead of status",
     "post (offset (y 31) 232) = post (offset (y 31) 424)", "post (offset (y 31) 232) = post (offset (y 31) 425)",
     "Tactic `rewrite` failed", "stores y m (offset (y 31) 425)"),
    ("LifetimeFailureImage", "matched", "shift the error payload by eight bytes",
     "4096*8", "4096*16", "Tactic `decide` proved that the proposition", "words = setup"),
    ("LifetimeFailureImage", "matched", "construct the sentinel in the wrong register",
     "0x92800000 + 8", "0x92800000 + 9", "Tactic `decide` proved that the proposition", "words = setup"),
    ("LifetimeFailureImage", "matched", "drop from the first pointer field",
     "addSP 0 8", "addSP 0 16", "Tactic `decide` proved that the proposition", "words = setup"),
    ("LifetimeFailureImage", "matched", "branch after the destructor entry",
     "Image.base/4 -", "Image.base/4 + 1 -", "Tactic `decide` proved that the proposition", "words = setup"),
    ("LifetimeFailureImage", "matched", "unwind only 272 bytes",
     "addSP 31 288", "addSP 31 272", "Tactic `decide` proved that the proposition", "words = setup"),
    ("LifetimeFailureImage", "frames", "resume one word after the first pair load",
     "words.drop 5", "words.drop 6", "Tactic `decide` proved that the proposition", "List.drop 6 words"),
    ("LifetimeFailureStores", "published", "expect the wrong MOVN immediate",
     "b == 0x92800000 + r", "b == 0x92800020 + r",
     "'change' tactic failed", "publish (List.take 3 words) (offset sp 704) lo hi m"),
    ("LifetimeFailureStores", "outside", "preserve final error byte",
     "sp.toNat + 728 ≤ q.toNat", "sp.toNat + 727 ≤ q.toNat",
     "omega could not prove the goal", "727 ≤ a"),
    ("LifetimeFailureStores", "intact", "treat sentinel byte as intact",
     "(hk : k < 704)", "(hk : k < 705)",
     "omega could not prove the goal", "BitVec.toNat sp"),
    ("LifetimeFailureStores", "rejected", "continue normally after failure",
     "(offset sp 288) = some 270", "(offset sp 288) = some 25",
     "Type mismatch", "Bridge.Edges.reserve (mark sp lo hi m) (offset sp 288) = some 25"),
    ("LifetimeFailureStores", "ledger", "reset the opening ledger on failure",
     "RecordMemory.Represents (mark sp lo hi m) (Bridge.record (offset sp 288)) s",
     "RecordMemory.Represents (mark sp lo hi m) (Bridge.record (offset sp 288)) Plan.blank",
     "Tactic `rewrite` failed", "RecordMemory.serialize Plan.blank"),
    ("LifetimeFailureExit", "restored", "return to the saved frame pointer",
     "z.pc = x 30", "z.pc = x 29", "Application type mismatch", "x 29"),
    ("LifetimeFailureExit", "restored", "skip the final link word",
     "i < 8 → read64", "i < 7 → read64", "Tactic `decide` proved that the proposition", "7 < 7"),
    ("LifetimeFailureExit", "restored", "retain the old stack pointer",
     "z.regs 31 = offset (y 31) 288", "z.regs 31 = y 31", "Application type mismatch", "y 31"),
    ("LifetimeOrder", "distinct", "allow the same allocation twice",
     "(ne : c ≠ d)", "(ne : c = d)", "Application type mismatch", "c ≠ d"),
    ("LifetimeOrder", "owner", "treat an empty length as unallocated",
     "decide ((v c).cap ≠ 0)", "decide ((v c).len ≠ 0)", "unsolved goals", "len"),
    ("LifetimeOrder", "exhausted", "accept an unmatched release",
     "| [], _::_ => none", "| [], _::_ => some []", "unsolved goals", "False"),
    ("LifetimeMemory", "Input.inside", "shorten the protected header span",
     "(x 0).toNat + 192 ≤", "(x 0).toNat + 191 ≤", "Application type mismatch", "191"),
    ("LifetimeMemory", "started", "change the first load to the saved frame pointer",
     "first : c = 0 → u.x 0 = x 0", "first : c = 0 → u.x 0 = x 29",
     "Type mismatch", "x 29"),
    ("LifetimeField", "Field.member", "release header base instead of payload",
     "t.x 0 ∈ owned v b", "t.x 19 ∈ owned v b", "Application type mismatch", "t.x 19"),
    ("LifetimeCalls", "walked", "drop the last call from the trace",
     "return (z,ps ++ qs)", "return (z,ps ++ qs.take 0)", "Tactic `rfl` failed", "List.take 0"),
    ("LifetimeTail", "popped", "lose last payload during the pop",
     "y 0 = t.x 0", "y 0 = t.x 1", "Application type mismatch", "y 0 = t.x 1"),
    ("LifetimeRun", "executed", "reverse release order at exit",
     "return (z,ps ++ qs)", "return (z,qs ++ ps)", "Tactic `rfl` failed", "List.range"),
    ("LifetimeProgram", "path", "return the opening ledger on refusal",
     "RecordMemory.Represents post (Bridge.record (Bridge.Init.sp x)) o.totals",
     "RecordMemory.Represents post (Bridge.record (Bridge.Init.sp x)) Plan.blank",
     "Application type mismatch", "Plan.blank"),
    ("LifetimeFailurePrefix", "held", "release the failed allocation too",
     "(List.range k).map b", "(List.range (k+1)).map b", "Application type mismatch", "k + 1"),
    ("LifetimeFailureFrame", "slots", "swap the saved frame pointer and link",
     "20,19,29,30]", "20,19,30,29]", "Tactic `decide` proved that the proposition", "savedReg"),
    ("LifetimeOutput", "footprint", "allow output to overlap the last column",
     "apart : ∀ c, c < 8", "apart : ∀ c, c < 7", "Application type mismatch", "c < 7"),
    ("LifetimeOutput", "footprint", "claim pre-release payload bytes survive",
     "z.mem q = r.cpu.mem q", "z.mem q = post q", "Application type mismatch", "post q"),
    ("LifetimeFailureCaller", "loadsError", "reload the high limb as the first error word",
     "200*4096", "208*4096", "Tactic `decide` proved that the proposition", "Boundary.Image.caller"),
    ("LifetimeFailureCaller", "observed", "swap the two returned error limbs",
     "reload r = some (-1,lo,hi)", "reload r = some (-1,hi,lo)", "Tactic `rfl` failed", "hi, lo"),
    ("LifetimeFailureCaller", "observed", "reload through the wrong saved register",
     "offset (r.regs 19) 200)", "offset (r.regs 20) 200)", "Tactic `rewrite` failed", "r.regs 19"),
    ("LifetimeFailureCleanup", "early", "include the first sentinel byte in the preserved prefix",
     "(bound : i < 704)", "(bound : i < 705)", "Application type mismatch", "i < 704"),
    ("LifetimeFailureCleanup", "error", "continue to the successful reservation block",
     "288) = some 270", "288) = some 25", "Application type mismatch", "some 25"),
    ("LifetimeRun", "exactTrace", "derive release membership from live length",
     "(v i).cap ≠ 0", "(v i).len ≠ 0", "Type mismatch", "len"),
    ("LifetimeProgram", "million", "forget one allocated column in the retail result",
     "(List.range 8).map b,some z", "(List.range 7).map b,some z", "Application type mismatch", "List.range 7"),
)


def dependency_controls(build):
    """The long names in this release also exercise wrapped Lean reports."""
    name = "LifetimeStack"
    filename = name + ".log"
    read = audit.base.caller.base.count_verify.checked
    original = (build / filename).read_text()
    lines = read(name, build, prints=audit.PRINTS)
    flat = "\n".join(lines) + "\n"
    audit.require("propext,\n Classical.choice,\n Quot.sound]" in original and flat != original,
                  "no wrapped dependency list")
    variants = {
        "admitted proof": original.replace("Classical.choice", "sorryAx", 1),
        "additional dependency": original.replace("Quot.sound]", "Quot.sound, unsafeCast]", 1),
        "hidden continuation": original.replace("\n Classical.choice", "\n hidden\n Classical.choice", 1),
        "unexpected order": original.replace("propext,\n Classical.choice", "Classical.choice,\n propext", 1),
        "wrong theorem": original.replace(".entered'", ".other'", 1),
        "duplicate report": original + lines[0] + "\n",
        "missing report": "\n".join(lines[1:]) + "\n",
    }
    with TemporaryDirectory(prefix="lifetime-reports-") as tmp:
        path = Path(tmp) / filename
        path.write_text(flat)
        audit.require(read(name, path.parent, prints=audit.PRINTS) == lines, "unwrapped dependency list")
        for label, text in variants.items():
            audit.require(text != original, "ineffective edit " + label)
            path.write_text(text)
            try:
                read(name, path.parent, prints=audit.PRINTS)
            except ValueError as exc:
                audit.require("output count" in str(exc) or "unexpected dependencies" in str(exc),
                              "unexpected diagnostic for " + label)
            else:
                raise ValueError("accepted " + label)
    return list(variants)


def exercise(build, lean_bin, jobs=1):
    audit.require(len({e[2] for e in EDITS}) == len(EDITS), "duplicate lifetime control")
    return bridge_controls.exercise(build, lean_bin, jobs, edits=EDITS, prints=audit.PRINTS)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for key in ("archive", "rebuilt", "lean-bin"):
        p.add_argument("--" + key, type=Path, required=True)
    p.add_argument("--jobs", type=int, choices=range(1, 5), default=2)
    args = p.parse_args()
    audit.separate_rebuild(args.archive, args.rebuilt)
    caller_archive.compare_proofs(args.archive / "proof", args.rebuilt)
    print(json.dumps({"report_changes": dependency_controls(args.rebuilt),
                      "lean_changes": exercise(args.rebuilt, args.lean_bin, args.jobs)}, indent=2))
