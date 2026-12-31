import HostTypedFloorCheck

/-! Recompute each ordinary reply. A successful scan supplies the typed
    live segment, the protected activation at every live prefix and a
    balanced return to the caller. -/
namespace Makoto.S1.Cooperative.Network.Typed.Fork
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192


variable {C : Type} {cur : Raw.Cursor C} {p : Schema.Program} {f : Func} {b : Raw.Budget}
  {cfg last cut : Raw.Config C} {s t root u : Calls.State} {n k slot : Nat}

namespace Floor

def scan (cur : Raw.Cursor C) (p : Schema.Program) (f : Func) (b : Raw.Budget)
    (root : Calls.State) (slot : Nat) :
    Nat → Raw.Config C → Calls.State → Option (Raw.Config C × Calls.State)
  | 0,c,s =>
    if pinned root slot c s && decide (s.saved.length = root.saved.length)
    then some (c,s) else none
  | n+1,c,s => do
    guard (pinned root slot c s)
    guard (decide (root.saved.length < s.saved.length) || clear cur slot c.live.stack)
    let .ok d := effectAt cur Calls.engine p f s c.live.stack | none
    let e := Raw.step cur p b d.advice c
    guard (Calls.shape p d.data && decide (e.status = .running ∧ d.result = none))
    scan cur p f b root slot n e.state d.data

theorem zero (ok : scan cur p f b root slot 0 cfg s = some (last,t)) :
    Pinned root slot cfg s ∧ s.saved.length = root.saved.length ∧ cfg = last ∧ s = t := by
  rw [scan] at ok
  split at ok
  · rename_i yes
    simp only [Bool.and_eq_true,decide_eq_true_eq] at yes
    exact ⟨held yes.1,yes.2,Prod.mk.inj (Option.some.inj ok)⟩
  · contradiction

theorem succ (ok : scan cur p f b root slot (n+1) cfg s = some (last,t)) :
    Pinned root slot cfg s ∧
    (s.saved.length = root.saved.length → clear cur slot cfg.live.stack = true) ∧
    ∃ d, Go cur Calls.engine p f b cfg s d ∧
      scan cur p f b root slot n (Raw.step cur p b d.advice cfg).state d.data = some (last,t) := by
  rw [scan] at ok
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded] at ok
  obtain ⟨_,here,_,away,ok⟩ := ok
  refine ⟨held here,fun eq => ?_,?_⟩
  · simpa [eq] using away
  split at ok
  · rename_i d hit
    simp only [Option.bind_eq_some_iff,Calls.guarded,Bool.and_eq_true,
      decide_eq_true_eq] at ok
    obtain ⟨_,⟨shape,status⟩,tail⟩ := ok
    exact ⟨d,⟨hit,shape,status⟩,tail⟩
  · contradiction

theorem reached (ok : scan cur p f b root slot n cfg s = some (last,t)) :
    Live cur Calls.engine p f b n cfg s last t ∧ t.saved.length = root.saved.length := by
  induction n generalizing cfg s with
  | zero =>
    obtain ⟨_,height,rfl,rfl⟩ := zero ok
    exact ⟨.here ..,height⟩
  | succ n ih =>
    obtain ⟨_,_,d,go,tail⟩ := succ ok
    exact ⟨.more go (ih tail).1,(ih tail).2⟩

theorem along (ok : scan cur p f b root slot n cfg s = some (last,t))
    (path : Live cur Calls.engine p f b k cfg s cut u) (within : k ≤ n) :
    Pinned root slot cut u ∧
    (k < n → u.saved.length = root.saved.length → clear cur slot cut.live.stack = true) := by
  induction path generalizing n with
  | here =>
    cases n with
    | zero => exact ⟨(zero ok).1,by omega⟩
    | succ n => exact ⟨(succ ok).1,fun _ => (succ ok).2.1⟩
  | @more k c z m v d go later ih =>
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨_,_,w,go',tail⟩ := succ ok
      have eq := go.1.symm.trans go'.1
      cases eq
      obtain ⟨hold,clear⟩ := ih tail (by omega)
      exact ⟨hold,fun lt => clear (by omega)⟩

#print axioms reached
#print axioms along
end Floor

def guarded (cur : Raw.Cursor C) (p : Schema.Program) (f : Func) (b : Raw.Budget)
    (n : Nat) (cfg : Raw.Config C) (s : Calls.State) (slot : Nat) :=
  Floor.scan cur p f b s slot n cfg s

def Protected (cur : Raw.Cursor C) (p : Schema.Program) (f : Func) (b : Raw.Budget)
    (n : Nat) (cfg : Raw.Config C) (s : Calls.State) (last : Raw.Config C)
    (t : Calls.State) (slot : Nat) : Prop :=
  guarded cur p f b n cfg s slot = some (last,t)

theorem Protected.live (ok : Protected cur p f b n cfg s last t slot) :
    Live cur Calls.engine p f b n cfg s last t := (Floor.reached ok).1

theorem Protected.along (ok : Protected cur p f b n cfg s last t slot)
    (path : Live cur Calls.engine p f b k cfg s cut u) (within : k ≤ n) :
    Floor.Pinned s slot cut u ∧
    (k < n → u.saved.length = s.saved.length → Floor.clear cur slot cut.live.stack = true) :=
  Floor.along ok path within

#print axioms Protected.live
#print axioms Protected.along
end Makoto.S1.Cooperative.Network.Typed.Fork
