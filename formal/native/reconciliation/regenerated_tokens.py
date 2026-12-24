"""Token observations for the two branch-type writes in Sail and generated C.

The Lean reader independently checks complete token lists against both
grammars. No compiler-generated name, expression or statement becomes
executable Lean source.
"""
import json
import re

if __package__:
    from . import branch_project
    from .sail_preflight import check
else:
    import branch_project
    from sail_preflight import check


TOKEN = re.compile(r"\s+|/\*[^*]*\*/|==|[a-zA-Z_]\w*|[=(){};,:]", re.ASCII)


def tokens(text, c):
    end = 0
    out = []
    for m in TOKEN.finditer(text):
        check(end == m.start(), "unknown branch token")
        end = m.end()
        if m[0].isspace() or (c and m[0] == "/* unreachable after return */"):
            continue
        check(not m[0].startswith("/*"), "unexpected branch comment")
        out.append(m[0])
    check(end == len(text), "unconsumed branch text")
    return out


def one(pattern, text, label):
    matches = list(re.finditer(pattern, text, re.M | re.S))
    check(len(matches) == 1, "expected one "+label)
    return matches[0]


def sail_tokens(directory, version):
    _, stubs, fetch = branch_project.inputs(directory, version)
    hint = one(r"^function Hint_Branch\b.*?^}", stubs, "hint")
    reset = one(r"if Branchtypetaken == BranchType_RESET then \{.*?__InstructionExecute\(\)",
                fetch, "reset")
    return [tokens(m[0], False) for m in (hint, reset)]


def suffix(word, prefix):
    m = re.fullmatch(re.escape(prefix)+r"(0|[1-9][0-9]{0,9})", word)
    check(m, "unexpected label "+word)
    return int(m[1])


def c_tokens(hint, fetch):
    h = tokens(hint, True)
    check(45 < len(h) < 80, "unexpected hint size")
    anchor = one(r"\bbool (zgaz3[0-9]+);\s+\1 = eq_zBranchType\(zBranchtypetaken, zBranchType_RESET\);",
                 fetch, "guard")
    tail = fetch[anchor.start():]
    stop = one(r"\}\s*\}\s*\{\s*zgsz3[0-9]+ = z__InstructionExecute\(UNIT\);", tail, "continuation")
    r = tokens(tail[:stop.start()+1], True)
    check(45 < len(r) < 90, "unexpected reset size")
    ids = [suffix(h[i], label) for i, label in
           ((9, "cleanup_"), (11, "end_cleanup_"), (13, "end_function_"),
            (15, "end_block_exception_"), (18, "zcbz3"))]
    ids += [suffix(r[1], "zgaz3"), suffix(r[13], "zgsz3"), suffix(r[22], "zgsz3"),
            suffix(r[r.index("goto")+1], "end_block_exception_")]
    check(fetch.count("end_block_exception_"+str(ids[-1])+": ;") == 1, "missing exception label")
    ids.append(suffix(h[26], "zgsz3") if h[20] == "{" else 0)
    return [h, r], ids


def string_list(ts):
    check(all(re.fullmatch(r"[a-zA-Z_]\w*|==|[=(){};,:]", t, re.ASCII) for t in ts), "unsafe token")
    return json.dumps(ts, separators=(",", ":"))


def literal(pair):
    a, b = pair
    return "⟨"+string_list(a)+",\n    "+string_list(b)+"⟩"


def declarations(name, a, b, nums, current):
    check(name in ("old", "fresh") and type(current) is bool, "unknown model")
    check(len(nums) == 10 and all(type(n) is int and 0 <= n < 10**10 for n in nums), "bad labels")
    code = "⟨true,.global⟩" if current else "⟨false,.localVar⟩"
    return f"""
def {name}Src : Tokens := {literal(a)}
def {name}Tgt : Tokens := {literal(b)}
def {name}Names : Labels := ⟨{','.join(map(str, nums))}⟩
def {name}Code : Code := {code}

theorem {name}Read :
    accepts {name}Src {name}Tgt {name}Names {name}Code {name}Code = true := by
  decide +kernel

theorem {name}Correct (s : Store) (trap : Bool) (arg : Option Kind) :
    source {name}Code s trap arg = compiled {name}Code s trap arg :=
  correspondence {name}Read s trap arg

#print axioms {name}Read
#print axioms {name}Correct
"""


HEADER = """import BranchReadback

namespace NiuePay.BranchObservations
open BranchHelper BranchWrites BranchReadback
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 90000000
"""


def routes(rows):
    check(len(rows) == 64 and all(type(top) is int and 0 <= top < 64 and type(width) is int
                                  and 0 <= width <= 64 and type(sign) is bool
                                  for top, width, sign in rows), "unexpected route types")
    return "[\n  "+",\n  ".join(f"⟨{t},{w},{str(s).lower()}⟩" for t, w, s in rows)+"]"


def witness(old, fresh, sail, generated):
    return ("import BranchSegments\nimport BranchInterpreter\n"+HEADER
            + declarations("old", *old, False)
            + declarations("fresh", *fresh, True)
            + "\ndef routesSrc : List Route := "+routes(sail["table"])
            + "\ndef targetRows : List Route := "+routes(generated["table"])
            + THEOREMS)


THEOREMS = """
def left := freshCode.toModel routesSrc
def right := freshCode.toModel targetRows

theorem bound : BranchTransfer.Matches left right :=
  BranchReadback.matched freshRead rfl rfl routesSrc targetRows (by decide +kernel) (by decide +kernel)

theorem mixed : accepts freshSrc oldTgt oldNames freshCode oldCode = false :=
  cannot_mix (by decide)

theorem transfer (last : Bool) : BranchTransfer.Retail left right last :=
  BranchTransfer.retail bound last

theorem stream : BranchWire.Retail left right :=
  BranchWire.retail bound

theorem cuts : BranchSegments.Retail left right BranchSegments.cuts :=
  BranchSegments.fixed bound

theorem allPrefixes (n : Nat) (s : Trajectory.Flat.State) (last : Bool) :
    let h := opened s.pc .reset last
    let r := Prefix.run BranchArbitrary.bounded n s
    Prefix.Boundary BranchArbitrary.bounded n r ∧
      ∃ v events, BranchHelper.State.pc v = r.state.pc ∧ List.length events = r.trace.length ∧
        ∀ lse dev,
          BranchInterpreter.drive BranchCode.sail left .sail lse dev r.trace.length s h = some (r.state,v,events) ∧
          BranchInterpreter.drive BranchCode.generated right .generated lse dev r.trace.length s h = some (r.state,v,events) :=
  by
    simp only [BranchInterpreter.simulation BranchCode.src bound.1,
      BranchInterpreter.simulation BranchCode.tgt (show Valid right from bound.2.2.2 ▸ bound.1)]
    exact BranchTransfer.arbitrary bound n s last

open Trajectory Trajectory.Flat Trajectory.RetailTrajectory in
theorem interpreted (last : Bool) :
    RetailResult.Checked sourceRows (RetailResult.result sourceRows) ∧
    ∃ t : Machine, ∃ v events, t.1.pc = 0x340000000 ∧ BranchHelper.State.pc v = t.1.pc ∧ v.kind = .ret ∧
      ∀ extra : RetailDecode.Memory,
        (∀ k, ¬ reserved k → (layout table extra t).bytes k = (boot extra).bytes k) ∧
        (∀ j : Fin 96, (layout table extra t).bytes (SailEntry.destination+j.val) =
          some (RetailResult.byteAt
            (BlockedChain.publish (RetailResult.result sourceRows).outcome.totals) j.val).toNat) ∧
        ∀ lse dev, let s := boot extra
          BranchInterpreter.drive BranchCode.sail left .sail lse dev 20069979 s (opened s.pc .reset last) =
            some (layout table extra t,v,events) ∧
          BranchInterpreter.drive BranchCode.generated right .generated lse dev 20069979 s (opened s.pc .reset last) =
            some (layout table extra t,v,events) := by
  simp only [BranchInterpreter.simulation BranchCode.src bound.1,
    BranchInterpreter.simulation BranchCode.tgt (show Valid right from bound.2.2.2 ▸ bound.1)]
  exact transfer last

#print axioms bound
#print axioms mixed
#print axioms transfer
#print axioms stream
#print axioms cuts
#print axioms allPrefixes
#print axioms interpreted
end NiuePay.BranchObservations
"""
