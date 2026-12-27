import HostFlowTiming
import HostArmJoin

/-! A normal exit resumes the next saved window. With no caller window
    the only successful exit is an explicit return. -/
namespace Makoto.S1.HostLive.StaticFlow.Sequence
open Schema Raw Full Goal Machine.VC
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable [Meaning] {allow : Policy} {p : Schema.Program} {f : Func} {args : List Full.Value}
  {spine : Raw.Spine Window} {x : Window} {s : Store} {code : Block}
  {low high n : Nat}

def Resumes (p : Schema.Program) (f : Func) (args : List Full.Value) :
    Raw.Spine Window → Store → Prop
  | .block x :: rest,t => Wrapper.Pending p f args (machine.rest x) t (Resumes p f args rest)
  | _,_ => False

def checkedStack (p : Schema.Program) (allow : Policy) : Raw.Spine Window → Prop
  | [] => True
  | .block y :: stack => chain p allow (machine.rest y) = true ∧ checkedStack p allow stack
  | _ => False

theorem needed (left : Resumes p f args spine s) : 0 < pendingTicks max spine := by
  induction spine with
  | nil => contradiction
  | cons task tail ih =>
    cases task with
    | loop => contradiction
    | block x =>
      rw [Resumes] at left
      rw [pendingTicks]
      cases e : machine.rest x with
      | nil =>
        rw [e] at left
        rw [paths]
        exact ih left.leave
      | cons stmt xs =>
        obtain ⟨k,site,sp⟩ := stmt
        cases k <;> simp [paths]

theorem smaller (left : Wrapper.Pending p f args code s (Resumes p f args spine))
    (bound : Timing low high n code spine) : n < high := by
  have upper := bound.2
  cases code with
  | nil =>
    have pos := needed left.leave
    rw [paths] at upper
    omega
  | cons stmt rest =>
    obtain ⟨k,site,sp⟩ := stmt
    cases k <;> simp only [paths] at upper <;> omega

theorem hostTail {k : StmtKind} {site : Nat} {sp : Schema.Span} {a : Site}
    {obs : Machine.Obs} {w u : Effects.World} {out : Store} {R : Store → Prop}
    (left : Wrapper.Pending p f args (⟨k,site,sp⟩::code) s R)
    (ready : HostLive.prepare p f s k = some a)
    (agree : a.op ∈ HostQuestions.Fixed.operations → HostQuestions.Fixed.Agrees p obs)
    (post : HostLive.Post obs a s w out u) : Wrapper.Pending p f args code out R := by
  obtain ⟨_,_,_,_,_,_,_,step,_,model,_,resume⟩ := left.headStep
  obtain ⟨_,_,τ,_,result⟩ := HostQuestions.symbolicPost step ready agree model post
  exact resume τ result.next out _ result.same result.model

theorem popped {i : Nat} {b : Raw.Budget} {obs : Machine.Obs} {w : Effects.World}
    {m : Calls.State} {Q : Machine.Goal Window} {I : Continue Window}
    (empty : machine.rest x = []) (rs : Machine.Tape obs)
    (left : Resumes p f args spine s) (stack : checkedStack p allow spine)
    (bound : Timing low high n (machine.rest x) spine)
    (next : ∀ y tail, Timing low high n (machine.rest y) tail →
      chain p allow (machine.rest y) = true → checkedStack p allow tail →
      Wrapper.Pending p f args (machine.rest y) s (Resumes p f args tail) →
      I (pos i y n tail) m w) :
    localGoal p b Q I (pos i x n spine)
      (effectAt machine (Machine.engine obs) p f ⟨m,w,rs⟩ (pos i x n spine).live.stack) := by
  have eq := machine.current x
  rw [empty,uncons] at eq
  have miss := Option.map_eq_none_iff.mp eq
  cases spine with
  | nil => contradiction
  | cons frame tail =>
    cases frame with
    | loop => contradiction
    | block y =>
      rw [Resumes] at left
      rw [checkedStack] at stack
      simp only [pos,effectAt,miss,localGoal,Raw.step,Raw.dispatch,Raw.fetch,Raw.moving,Raw.Config.set]
      apply next y tail _ stack.1 stack.2 left
      simpa only [Timing,empty,paths,pendingTicks] using bound

#print axioms hostTail
#print axioms popped
end Makoto.S1.HostLive.StaticFlow.Sequence
