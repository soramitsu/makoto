import LoanCallerSyntax

namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.LoopCheck.Receipt.Caller
open Control Steps Contracts Recognize.Issuance
open NativeProof EvidenceReplay Windows CoreJson Sequence.Certificates
open Makoto.S1.Bridge.LoanGoals.LoanWeights
open Makoto.S1.CoreVC.Native
open Lengths.SourceValues (Octet ValidPair)
open MakotoPkg.m_main (T_Pair)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000

/-! The statement names used by the printer depend on the count
frame, declaration origins, call sites and lexical order of the joins.
The earlier reader checks annotations, types, contracts and execution. -/

def localName (d : Schema.LocalDecl) : Option (String × Nat) :=
  if d.ghost then none
  else match d.origin with
  | .Source n 0 => some (n,0)
  | .Temp k => some ("",k)
  | _ => none

def frameNames (gate : Bool) : List (String × Nat) :=
  [("n",0),("p",0),("left",0),("total",0)] ++
    (List.range (if gate then 6 else 5)).map (fun i => ("",i))

def dispatch (i : Nat) : Schema.Stmt → Bool
  | ⟨.Call none (.Fn 8) [.Mut ⟨1,[]⟩] [],site,_⟩ => site == i
  | _ => false

def test (dst src site : Nat) : Schema.Stmt → Bool
  | ⟨.Let d (.Binary .Gt (.Copy s) (.Const (.Int "0" .U8))),i,_⟩ =>
    (dst == d && src == s && site == i)
  | _ => false

def nested (j k : Nat) (s : Schema.Stmt) : Option Unit := do
  let .While [t] (.Copy g) [_] [_] [u,w] false := s.kind | none
  let .If (.Copy b) [call,leave] [skip] := w.kind | none
  let .Break 0 := leave.kind | none
  let .Continue 1 := skip.kind | none
  guard (s.site == j && test k 0 (j+1) t && g == k && test (k+1) 2 (j+2) u &&
    b == k+1 && w.site == j+3 && dispatch (j+4) call && leave.site == j+5 && skip.site == j+6)

def variant : Raw → Option Bool
  | [loop] => (nested 9 7 loop).map fun _ => false
  | [w,t,branch] => do
    let .If (.Copy 7) [loop] [skip] := branch.kind | none
    let .Continue 0 := skip.kind | none
    guard (skip.site == 19 && branch.site == 11 && dispatch 9 w && test 7 2 10 t)
    nested 12 8 loop
    return true
  | _ => none

def tailBlock (b : Raw) : Option Bool := do
  let callee :: ret :: inc :: sum :: rest := b | none
  guard ([callee.site,ret.site,inc.site,sum.site] == [5,6,7,8])
  let .Call (some 5) (.Fn 10) [.Value (.Copy 2),.Mut ⟨1,[]⟩] [] := callee.kind | none
  let .Assign ⟨2,[]⟩ (.Copy 5) := ret.kind | none
  let .Let 6 (.Binary .Add (.Copy 3) (.Const (.Int "1" .U16))) := inc.kind | none
  let .Assign ⟨3,[]⟩ (.Copy 6) := sum.kind | none
  variant rest

def origin (p : Schema.Program) : Option Bool := do
  let f ← p.fns[9]?
  let [start,left,total,loop,last,stop] := (← f.body) | none
  let .Let 2 (.Use (.Copy 0)) := left.kind | none
  let .Let 3 (.Use (.Const (.Int "0" .U16))) := total.kind | none
  let .While [cond] (.Copy 4) [_] [_] body false := loop.kind | none
  let .Return (some (.Copy 3)) := stop.kind | none
  let gate ← tailBlock body
  let i := if gate then 20 else 16
  guard (f.name.modName == "main" && f.name.name == "count" &&
    left.site == 1 && total.site == 2 && loop.site == 3 &&
    dispatch 0 start && test 4 2 4 cond && dispatch i last && i < stop.site &&
    (← f.locals.mapM localName) == frameNames gate)
  return gate

def site (plan : Plan) : Rule → Need
  | .start => one 3 "invariant_entry"
  | .join | .gateJoin => one 3 "invariant_preserved"
  | .rank | .gateRank => one 3 "termination"
  | .guarded => one 5 "precondition"
  | .plus => one 7 "overflow"
  | .inner => one 9 "invariant_entry"
  | .gateInner => one 12 "invariant_entry"
  | .stay => one 15 "invariant_preserved"
  | .down => one 15 "termination"
  | .deadStay => one 18 "invariant_preserved"
  | .deadDown => one 18 "termination"
  | .resume => one 19 "invariant_preserved"
  | .resumeDown => one 19 "termination"
  | .done | .gateDone => one plan.done "postcondition"

/-- The plan alone cannot distinguish the two sets of control premises. -/
theorem reused (plan : Plan) :
    site plan .join = site plan .gateJoin ∧ site plan .rank = site plan .gateRank ∧
    frameNames false ≠ frameNames true := by
  refine ⟨rfl,rfl,?_⟩
  intro eq
  have lengths := congrArg List.length eq
  simp [frameNames] at lengths

#print axioms reused
end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.LoopCheck.Receipt.Caller
