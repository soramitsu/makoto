import HostTaskEchoCharge

/-! Follow the actual larger-budget parent until the next shared
    clone. The path can include any number of failed accept retries.
    The rank bounds this local search. A search miss stays open. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
open Mutex (Start generic)
open Mutex.Accept
open HostReserve.VC.Package.Echo.Parent (emptyObs root grant)
variable {p : Schema.Program} {f : Func} {b big : Raw.Budget}
    {q u w : Start} {m : Driver emptyObs} {o : Heap.Oracle}
    {j : Post.Task} {stop final : Post.Config} {ops : List Nat}

namespace Again

abbrev atPC (q : Start) := Raw.Full.place Raw.machine q.ctrl.live.stack

def walk (p : Schema.Program) (b : Raw.Budget) : Nat → Start → Option Start
  | 0,_ => none
  | n+1,q =>
    if sharedCopy q then some q else do
      let u ← ordinary b p [atPC q] q
      walk p b n u

def nextCopy (p : Schema.Program) (b : Raw.Budget) (q : Start) : Option Start := do
  guard (!sharedCopy q)
  walk p b (Raw.rank b q.ctrl+1) q

inductive Returns (p : Schema.Program) (b : Raw.Budget) : Start → List Nat → Start → Prop where
  | atEnd {q : Start} (hit : sharedCopy q = true) : Returns p b q [] q
  | step {q u w : Start} {ops : List Nat}
      (before : sharedCopy q = false) (move : ordinary b p [atPC q] q = some u)
      (tail : Returns p b u ops w) : Returns p b q (atPC q :: ops) w

variable {n : Nat}

theorem walked (ok : walk p b n q = some u) : ∃ ops, Returns p b q ops u := by
  induction n generalizing q with
  | zero => contradiction
  | succ n ih =>
    rw [walk] at ok
    split at ok
    next hit => cases ok; exact ⟨[],.atEnd hit⟩
    next before =>
      obtain ⟨v,move,go⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨xs,tail⟩ := ih go
      exact ⟨_,.step (Bool.eq_false_iff.mpr before) move tail⟩

theorem Returns.replay (path : Returns p b q ops u) (limit : Raw.rank b q.ctrl < n) :
    walk p b n q = some u := by
  induction path generalizing n with
  | atEnd hit =>
    cases n with
    | zero => omega
    | succ => rw [walk,if_pos hit]
  | step before move _ ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [walk,if_neg (Bool.eq_false_iff.mp before)]
      have lt := ((moved move).passage (by simp)).rank
      simp only [move,Option.bind_eq_bind,Option.bind_some]
      exact ih (by omega)

theorem nextIff : nextCopy p b q = some u ↔ ∃ ops, ops ≠ [] ∧ Returns p b q ops u := by
  simp only [nextCopy,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,Bool.not_eq_true']
  constructor
  · rintro ⟨_,notHere,ok⟩
    obtain ⟨ops,path⟩ := walked ok
    refine ⟨ops,?_,path⟩
    rintro rfl
    cases path with
    | atEnd yes => rw [notHere] at yes; contradiction
  · rintro ⟨ops,nonempty,path⟩
    have ran := path.replay (Nat.lt_succ_self _)
    cases path with
    | atEnd => contradiction
    | step before _ _ => exact ⟨(),before,ran⟩

theorem Returns.arrived (path : Returns p b q ops u) : sharedCopy u = true := by
  induction path with
  | atEnd hit => exact hit
  | step _ _ _ ih => exact ih

theorem prepend {c t z : Post.Config} {e g v : HostBox.Memory emptyObs}
    (step : Live Raw.machine (generic o) p f b 1 c e t g)
    (rest : Live Raw.machine (generic o) p f b n t g z v) :
    Live Raw.machine (generic o) p f b (n+1) c e z v := by
  cases step with
  | more one tail => cases tail;exact .more one rest

theorem Returns.path (h : Returns p b q ops u) (more : ops ≠ []) : Moved b p ops q u := by
  induction h with
  | atEnd => contradiction
  | @step q v u xs before move tail ih =>
    have first := moved move
    cases xs with
    | nil => cases tail;exact first
    | cons i rest =>
      have next := ih (by simp)
      obtain ⟨f,slot,path⟩ := first.actual
      obtain ⟨g,found,run⟩ := next.actual
      cases Option.some.inj (slot.symm.trans found)
      refine ⟨⟨f,slot,?_⟩,next.same.trans first.same,next.cursor.trans first.cursor,
        next.stock.trans first.stock,next.clear,next.errorSlot⟩
      intro o
      exact prepend (path o) (run o)

#print axioms walked
#print axioms Returns.replay
#print axioms nextIff
#print axioms Returns.arrived
#print axioms Returns.path
end Again
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
