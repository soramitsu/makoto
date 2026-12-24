import CoreVCMixedMachine
import Soundness

namespace Makoto.S1.CoreVC.Native.OpenCore
open Bridge
open Machine (Config Label step Prefix Finishes Safe)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000
/- S1 observes exactly one unmonitored machine transition at a time.
Step failure on a nonempty control stack is an ordinary observable
fault. The contract on the operation never selects a transition. -/
def failure : Fault := ⟨0,0,"stuck Core machine",0⟩

def delta (p : Schema.Program) (s : Config) : Except Fault Config :=
  match step p s with
  | none => .error failure
  | some (_,t) => .ok t

def Edge (p : Schema.Program) (s t : Config) : Prop :=
  ∃ l, step p s = some (l,t) ∧ Machine.Valid p l

def instruction (p : Schema.Program) : Op Config where
  run s r := delta p s = r
  domain s := ∃ t, Edge p s t
  post := Edge p
  valid := by
    rintro s ⟨t,l,h,v⟩
    have next : delta p s = .ok t := by simp [delta,h]
    exact ⟨⟨t,next⟩,fun _ r => ⟨t,r.symm.trans next,l,h,v⟩⟩

variable {p : Schema.Program} {s t : Config} {l : Label} {n : Nat} {u : State}

theorem enabled (h : step p s = some (l,t)) : s.stack.isEmpty = false := by
  rcases s with ⟨stack,frame⟩
  cases stack
  · contradiction
  · rfl

theorem halted (h : s.stack.isEmpty = true) : step p s = none := by
  rcases s with ⟨stack,frame⟩
  cases stack
  · rfl
  · contradiction

/-- The decreasing relation is defined on all configurations.
A successor must itself have a finite continuation. This is a proof
obligation, never a test in delta. -/
def Shorter (p : Schema.Program) (t s : Config) :=
  (∃ l, step p s = some (l,t)) ∧ ∃ u, Safe p u t

theorem accessible (h : Finishes p u s n) : Acc (Shorter p) s := by
  induction h with
  | halted =>
    constructor
    rintro _ ⟨⟨_,edge⟩,_⟩
    contradiction
  | next transition _ _ ih =>
    constructor
    rintro t ⟨⟨_,edge⟩,_⟩
    cases (Prod.mk.inj (Option.some.inj (transition.symm.trans edge))).2
    exact ih

def order (p : Schema.Program) : Order Config where
  less := Shorter p
  wf := by
    constructor
    intro s
    constructor
    rintro _ ⟨_,_,_,fin⟩
    exact accessible fin

theorem edge_observed (e : Edge p s t) : (instruction p).run s (.ok t) := by
  obtain ⟨l,next,_⟩ := e
  change delta p s = _
  simp [delta,next]

#print axioms enabled
#print axioms accessible
#print axioms edge_observed
end Makoto.S1.CoreVC.Native.OpenCore
