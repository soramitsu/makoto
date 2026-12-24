import BranchObserved
import SailPiece00

/-! Recover the first three transfers from the actual retail entry.
A nonbranch advances the PC without issuing a branch announcement.
With sampling disabled it has the same effect on this projection as
fallthrough. Keep the reset branch separate from ordinary retirement. -/
namespace NiuePay.BranchHelper
open Trajectory.Dispatch (Origin)
open RetailDecode (Registers Memory Effect)
open SailControl (Plan)
open SailPiece00 (pointer header initial)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 300000000

def issued (r : Registers) (p : Plan) (yes : Bool) : Request :=
  match p with
  | .jump a true => .branch a .call
  | .jump a false => .branch a .direct
  | .ret => .branch (r 30) .ret
  | .flags a .. | .compare a .. | .test a .. => if yes then .branch a .direct else .fall

def profile64 : Config := ⟨0,false,false,false⟩

def recover (s : SailEntry.State) (w : Nat) : Option Request := do
  if SailControl.isBranch w then
    let p ← SailControl.fromSource s.pc w
    let yes ← BranchCalls.taken .sail s.regs p
    return issued s.regs p yes
  else return .fall

def walk : Nat → SailEntry.State → Option (List Request)
  | 0, _ => some []
  | n+1, s => do
    let (t,_) ← SailEntry.compute pointer header s
    let req ← recover s (RetailTrace.word RetailTraceData.pages s.pc)
    let a ← step original profile64 ⟨s.pc,.call,false,false,false⟩ req
    guard (a.state.pc = t.pc)
    return req :: (← walk n t)

def first : List Request :=
  List.replicate 6 .fall ++ [.branch 0x100177080 .call] ++
  List.replicate 19 .fall ++ [.branch 0x10018498c .call,.fall,.branch 0x1001849a0 .direct]

theorem entry : walk 29 initial = some first := by decide +kernel

def start (m : Model) : Option State := do
  let b ← step m profile64 ⟨0,.call,false,false,false⟩ (.branch 0 .reset)
  return { b.state with pc := initial.pc }

def track (m : Model) : List Request → State → Option (List (Nat × Kind))
  | [], _ => some []
  | req::rs, s => do
    let u ← step m profile64 s req
    return (u.state.pc,u.state.kind) :: (← track m rs u.state)

def trace (m : Model) (rs : List Request) := (start m).bind (track m rs)

def comparison (rs : List Request) : Option (List Nat) := do
  let a ← trace original rs
  let b ← trace recent rs
  guard (a.map Prod.fst = b.map Prod.fst)
  return ((a.zip b).zipIdx 1).filterMap fun ((x,y),i) => if x.2 = y.2 then none else some i

theorem disagreement :
    (walk 29 initial).bind comparison = some [1,2,3,4,5,6,29] := by
  rw [entry]
  decide +kernel

theorem finalKinds :
    (trace original first).bind List.getLast? = some (0x1001849a0,.call) ∧
    (trace recent first).bind List.getLast? = some (0x1001849a0,.direct) ∧
    (start original).map State.kind = some .call ∧ (start recent).map State.kind = some .reset := by
  decide +kernel

theorem repaired (rs : List Request) : trace recent rs = trace candidate rs := by
  rw [adjusted]

#print axioms entry
#print axioms disagreement
#print axioms finalKinds
#print axioms repaired
end NiuePay.BranchHelper

namespace NiuePay.BranchHelper
open Trajectory.Dispatch (Origin)
open RetailDecode (Registers Memory Effect)
open SailControl (Plan readX)
open BranchCalls (tree taken env)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000

/-- Derive the branch request from the final event in the ordered call
tree. The preceding events and register writes are checked by retire. -/
def request : Option Effects.Event → Option Request
  | some (.BranchTo,[a,128,_]) => some (.branch a .direct)
  | some (.BranchTo,[a,129,0]) => some (.branch a .call)
  | some (.BranchTo,[a,130,0]) => some (.branch a .ret)
  | some (.BranchNotTaken,[128,1]) => some .fall
  | _ => none

def next (pc : Nat) : Request → Nat
  | .fall => (pc+4)%2^64
  | .branch a _ => a

def ordered (o : Origin) (r : Registers) (pc : Nat) (p : Plan) (t : Effects.Tree) := do
  let yes ← taken o r p
  request (t.observe (CarryBody.compiled o) (env r pc p) (fun _ => yes)).getLast?

theorem lastEvent (o : Origin) (r : Registers) (pc : Nat) (p : Plan) (ok : BranchCalls.Valid p) :
    ordered o r pc p (tree p) = (taken o r p).map (issued r p) := by
  have calls (t : Effects.Tree) (v : Effects.Env) (b : Bool) :
      t.observe (CarryBody.compiled o) v (fun _ => b) = t.observe false v (fun _ => b) := by
    cases o
    · rfl
    · exact (Effects.equivalence t v _).1
  simp only [ordered,calls]
  have fit (a : Nat) (lt : a < 2^64) (k : Kind) :
      some (Request.branch (Effects.arg0.pair (fun _ => a)).1 k) = some (.branch a k) := by
    rw [BranchCalls.value _ lt]
  cases p with
  | ret => rfl
  | jump a link => cases link <;> exact fit _ ok _
  | flags a d =>
    simp only [tree,taken]
    cases Condition.checkFlags o (r 32) d with
    | none => rfl
    | some b =>
      cases b
      · rfl
      · exact fit _ ok _
  | compare a t width zero =>
    simp only [tree,taken]
    cases (readX r t width == 0) == zero
    · rfl
    · exact fit _ ok _
  | test a t bit =>
    simp only [tree,taken]
    cases (readX r t 32).testBit bit
    · rfl
    · exact fit _ ok _

theorem pcEq (o : Origin) (r : Registers) (pc : Nat) (p : Plan) :
    (taken o r p).map (fun yes => next pc (issued r p yes)) =
      (SailControl.effect r pc p).map Effect.next := by
  cases p with
  | ret => rfl
  | jump a link => cases link <;> rfl
  | flags a d =>
    simp only [taken,Condition.flagsEq,SailControl.effect]
    cases SailControl.holds (r 32) d with
    | none => rfl
    | some b => cases b <;> rfl
  | compare a t width zero =>
    simp only [taken,SailControl.effect]
    cases (readX r t width == 0) == zero <;> rfl
  | test a t bit =>
    simp only [taken,SailControl.effect]
    cases (readX r t 32).testBit bit <;> rfl

theorem issuedNormal (r : Registers) (p : Plan) (yes : Bool) : Normal (issued r p yes) := by
  cases p with
  | jump a link => cases link <;> simp [issued,Normal]
  | _ => cases yes <;> simp [issued,Normal]

#print axioms lastEvent
#print axioms pcEq
#print axioms issuedNormal

theorem retired (m : Model) (ok : Valid m) (s : State) (req : Request)
    (fit : next s.pc req < 2^64) :
    ∃ u, step m profile64 s req = some u ∧ u.state.pc = next s.pc req := by
  cases req with
  | fall => exact ⟨_,rfl,rfl⟩
  | branch a k =>
    simp only [step, plain (cfg := profile64) ok rfl rfl (x := a) fit]
    exact ⟨_,rfl,rfl⟩

/-- Every successfully executed, in-range transfer at a covered site.
The request is obtained from the ordered calls of both implementations.
The regular expression for the Sail source and the C parser are outside
the kernel. The machine state, flags, data memory and old kind are free. -/
theorem covered {pc w : Nat} (site : (pc,w) ∈ HiddenRegisters.sites)
    (branch : SailControl.isBranch w = true) (r : Registers) (mem : Memory)
    {e : Effect} (done : RetailDecode.execute r mem pc w = some e)
    (fit : e.next < 2^64) :
    ∃ req p t q, (∀ o, Body.request o w = some req) ∧
      Body.action pc req = some (.branch p) ∧ Effects.lookup req = some t ∧
      (∀ o, BranchCalls.invoke o r pc p t = some e ∧ ordered o r pc p t = some q) ∧
      Normal q ∧ next pc q = e.next ∧ ∀ m, Valid m → ∀ s : State, s.pc = pc →
        ∃ u, step m profile64 s q = some u ∧ u.state.pc = e.next := by
  obtain ⟨req,t,p,asked,act,hit,same⟩ := BranchCalls.sites site branch
  obtain ⟨small,plan⟩ := BranchCalls.raw _ _ _ act
  have ok := BranchCalls.valid _ _ _ plan
  have eq := BranchCalls.shape pc req t p small hit plan
  subst t
  have eqn (o : Origin) : BranchCalls.invoke o r pc p (tree p) = some e := (same o r mem).trans done
  have origin (o : Origin) : taken o r p = taken .sail r p := by
    cases p <;> simp [taken,Condition.flagsEq]
  have h := pcEq .sail r pc p
  rw [← BranchCalls.recovered .sail r pc p ok,eqn,Option.map_some] at h
  obtain ⟨yes,bit,nxt⟩ := Option.map_eq_some_iff.mp h
  refine ⟨req,p,tree p,issued r p yes,asked,act,hit,?_,issuedNormal _ _ _,nxt,?_⟩
  · intro o
    exact ⟨eqn o,by rw [lastEvent _ _ _ _ ok,origin,bit,Option.map_some]⟩
  · intro m valid s hs
    rw [← nxt,← hs] at fit ⊢
    exact retired m valid _ _ fit

#print axioms retired
#print axioms covered
end NiuePay.BranchHelper
