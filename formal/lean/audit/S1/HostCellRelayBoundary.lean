import HostCellRelaySockets

/-! Every continuation of the ordinary parent strictly decreases
    the existing Core rank. Reach a stopping cursor or the first
    refused instruction without an external search bound. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Relay.Entry.Socket
open Schema Raw.Full Raw.Full.Goal Mutex.Accept
open Mutex (Start Table generic)
open Constructor.Entry.Transcript (agrees later unused)
open HostReserve.VC.Package.Echo.Parent (emptyObs grant root)
open Worker.Joint.Single (cells)
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192

variable {p : Schema.Program} {s : Mutex.Chain} {f : Func} {q u v : Start}
    {xs : List Nat} {n : Nat} {o : Heap.Oracle} {rs : Race.Tape}

abbrev site (q : Start) := place Raw.machine q.ctrl.live.stack

def endpoint (q : Start) := spent Raw.machine root.budget q.ctrl || sharedCopy q

abbrev proceed (p : Schema.Program) (f : Func) (q : Start) :=
  runPath p f [site q] q

abbrev fuel (q : Start) := Raw.rank root.budget q.ctrl + 1

theorem decreases (step : proceed p f q = some u) : fuel u < fuel q := by
  rw [proceed,runPath,runPathAt] at step
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded] at step
  obtain ⟨_,_,step⟩ := step
  split at step <;> try contradiction
  rename_i d did
  simp only [Option.bind_eq_some_iff,Calls.guarded,runPathAt,Option.some.injEq,
    Bool.and_eq_true,beq_iff_eq] at step
  obtain ⟨_,⟨⟨_,continued⟩,_⟩,_,_,rfl⟩ := step
  exact Nat.succ_lt_succ (Raw.decreases Raw.machine p root.budget d.advice q.ctrl
    (by rw [continued];rfl))

inductive Segment (p : Schema.Program) (f : Func) : Start → List Nat → Start → Prop where
  | here {q : Start} : Segment p f q [] q
  | next {q u v : Start} {xs : List Nat} (before : endpoint q = false) (go : proceed p f q = some u)
      (rest : Segment p f u xs v) : Segment p f q (site q :: xs) v

def Miss (p : Schema.Program) (f : Func) (q : Start) :=
  endpoint q = false ∧ proceed p f q = none

theorem reach (p : Schema.Program) (f : Func) (q : Start) :
    ∃ xs u, Segment p f q xs u ∧ (endpoint u = true ∨ Miss p f u) := by
  suffices ∀ bound, ∀ v : Start, fuel v ≤ bound →
      ∃ xs u, Segment p f v xs u ∧ (endpoint u = true ∨ Miss p f u) from
    this (fuel q) q (Nat.le_refl _)
  intro bound
  induction bound with
  | zero =>
    intro v low
    unfold fuel at low
    omega
  | succ bound ih =>
    intro v low
    cases before : endpoint v with
    | true => exact ⟨[],v,.here,.inl before⟩
    | false =>
      cases step : proceed p f v with
      | none => exact ⟨[],v,.here,.inr ⟨before,step⟩⟩
      | some t =>
        have less := decreases step
        obtain ⟨xs,u,ran,last⟩ := ih t (by omega)
        exact ⟨_,u,.next before step ran,last⟩

theorem Segment.checked (steps : Segment p f q xs u) :
    runPath p f xs q = some u ∧ xs.length + fuel u ≤ fuel q := by
  induction steps with
  | here => exact ⟨rfl,by simp⟩
  | next _ go _ ih =>
    have less := decreases go
    exact ⟨prepend go ih.1,by rw [List.length_cons]; omega⟩

private theorem advance :
    walk p f (n+1) q = if endpoint q then some ([],q) else
      (proceed p f q).bind fun u => (walk p f n u).map fun pair => (site q :: pair.1,pair.2) := by
  rw [walk]
  split
  · rename_i yes
    rw [if_pos (show endpoint q = true from yes)]
    rfl
  rename_i no
  rw [if_neg (show ¬endpoint q = true from no)]
  change ((proceed p f q).bind _) = _
  cases proceed p f q with
  | none => rfl
  | some u =>
    simp only [Option.bind_some]
    cases walk p f n u <;> rfl

theorem Segment.stop (steps : Segment p f q xs u) (last : endpoint u = true) (n : Nat) :
    walk p f n q = if xs.length < n then some (xs,u) else none := by
  induction steps generalizing n with
  | here =>
    cases n with
    | zero => rfl
    | succ n => rw [advance,if_pos last,if_pos (by simp)]
  | next before go _ ih =>
    cases n with
    | zero => rfl
    | succ n =>
      rw [advance,if_neg (Bool.eq_false_iff.mp before),go,Option.bind_some,ih last n,
        List.length_cons]
      simp only [Nat.succ_lt_succ_iff]
      split <;> rfl

theorem Segment.refused (steps : Segment p f q xs u) (miss : Miss p f u) (n : Nat) :
    walk p f n q = none := by
  induction steps generalizing n with
  | here =>
    cases n with
    | zero => rfl
    | succ n => rw [advance,if_neg (Bool.eq_false_iff.mp miss.1),miss.2]; rfl
  | next before go _ ih =>
    cases n with
    | zero => rfl
    | succ n =>
      rw [advance,if_neg (Bool.eq_false_iff.mp before),go,Option.bind_some,ih miss n]
      rfl

#print axioms decreases
#print axioms reach
#print axioms Segment.checked
#print axioms Segment.stop
#print axioms Segment.refused
end Makoto.S1.HostLive.StaticFlow.CellStep.Relay.Entry.Socket
