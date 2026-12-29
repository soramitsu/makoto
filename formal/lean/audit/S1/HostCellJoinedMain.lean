import HostCellJoinedBoot

/-! Interpret maximal paths at the source signature of the entry
    marked mayDiverge. Every reachable phase has a path to the indicated result.
    An unexpected refusal or a deadlock is observable and excluded. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Joined
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open Choices Decision Race
set_option autoImplicit false
set_option maxHeartbeats 4300000
set_option maxRecDepth 8192

open Nested.After.Minimum

def header (f : Func) : Bool :=
  f.params.isEmpty && f.requires.isEmpty && f.ensures.isEmpty &&
    f.mayDiverge && decide (f.ret = .Int .U8)

def mainSlot (p : Schema.Program) : Bool := p.entry == some 10 && p.fns[10]?.any header

def Law [Meaning] (p : Schema.Program) (f : Func) (o : Heap.Oracle)
    (tape : Race.Tape) (start : Phase) : Prop :=
  ∀ k y, Path (Step p f o tape) start k y →
    k ≤ 64 + turns o ∧ y ≠ .refused ∧
    (∃ j, Path (Step p f o tape) y j (.jobs (Decision.verdict o))) ∧
    ((∀ z, ¬Step p f o tape y z) ↔ y = .jobs (Decision.verdict o)) ∧
    ∀ v, y = .jobs (.exit v) → v = number 2 .U8 ∧ ∀ t, Promises p f [] t v

structure Main [Meaning] (p : Schema.Program) (f : Func) (c : Ctrl) (t : Store) : Prop where
  index : p.entry = some 10
  slot : p.fns[10]? = some f
  first : Raw.beginAt Raw.machine p 10 = some c
  frame : Calls.prepare p f [] = some t
  admissible : Static.Admissible p f []
  requires : Requires p f []
  result : f.ret = .Int .U8
  mayDiverge : f.mayDiverge = true
  run : ∀ o tape, Law p f o tape (entry f c t)

variable [Meaning] {p : Schema.Program} {bs : List UInt8} {s : Chain} {f : Func}
    {o : Heap.Oracle} {tape : Race.Tape} {start : Phase}

theorem safety (empty : f.ensures = [])
    (h : Finishes (Step p f o tape) (.jobs (Decision.verdict o)) (64 + turns o) start) :
    Law p f o tape start := by
  intro k y path
  obtain ⟨bound,left⟩ := residual h path
  obtain ⟨future,stopped⟩ := terminal left
  refine ⟨bound,?_,future,stopped,?_⟩
  · rintro rfl
    have stop : ∀ z, ¬ Step p f o tape .refused z := by intro _ step; cases step
    cases stopped.mp stop
  · rintro v rfl
    have stop : ∀ z, ¬ Step p f o tape (.jobs (.exit v)) z := by
      intro z step
      cases step with
      | jobs move => cases move
    have eq := stopped.mp stop
    unfold Decision.verdict at eq
    split at eq <;> cases eq
    exact ⟨rfl,fun t => by simp [Promises,Raw.Full.Goal.Post,empty]⟩

theorem checked (dec : Decision.inspect bs = some (p,s)) (ok : Prefix.verified p = true)
    (sig : mainSlot p = true) : ∃ f c t, Main p f c t := by
  obtain ⟨_,f,c,t,slot,first,frame,run⟩ := fromBytes dec ok
  simp only [mainSlot,slot,Option.any_some,header,Bool.and_eq_true,List.isEmpty_iff,
    decide_eq_true_eq,beq_iff_eq] at sig
  obtain ⟨index,⟨⟨⟨args,pre⟩,post⟩,d⟩,ret⟩ := sig
  refine ⟨f,c,t,index,slot,first,frame,?_,?_,ret,d,fun o tape => safety post (run o tape)⟩
  · constructor <;> simp [args]
  · simp [Requires,Within,pre]

#print axioms safety
#print axioms checked

end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Joined
