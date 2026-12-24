import OpenCoreObserve
import OpenCoreGenerate

namespace Makoto.S1.CoreVC.Native.OpenCore
open Bridge
open Machine (Config Label step Prefix Finishes Safe)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000
variable {p : Schema.Program} {i : Nat} {xs : List Int} {c d : Config}
  {x : Flow Result} {g : Prop} {n : Nat} {l : Label}

theorem complete_run (r : Makoto.S1.Run (translate p xs) (execute p i xs) c d x g)
    (ok : g) (done : x ≠ .cut) : Ready p i xs c := by
  cases r with
  | cut => contradiction
  | repeatRound => exact ok.1
  | leave => exact ok.1

theorem readyAt (h : Makoto.S1.Correct (translate p xs)) (start : Begins p i xs c) :
    Ready p i xs c := by
  obtain ⟨_,_,_,_,r,ok,_⟩ := h.total i c start rfl
  exact complete_run r ok (by simp)

theorem obligations (p : Schema.Program) (xs : List Int) :
    AllGoals (translate p xs) ↔ ∀ i c, Begins p i xs c → Ready p i xs c :=
  ⟨fun h _ _ pre => (h _ _ pre).1,fun h i c pre => preserve (h i c pre)⟩

/-- Exactness is unconditional. This is a property of the translated
program and the S1 observation rules, independent of receipt replay. -/
theorem exactness (p : Schema.Program) (xs : List Int) :
    AllGoals (translate p xs) ↔ Makoto.S1.Correct (translate p xs) :=
  ⟨Makoto.S1.sound,fun h => (obligations p xs).mpr (fun _ _ pre => readyAt h pre)⟩

structure Strong (p : Schema.Program) (i : Nat) (xs : List Int) (c : Config) : Prop where
  terminates : Terminates (translate p xs) (execute p i xs) c
  finite : ¬ ∀ n, ∃ d, Prefix p c n d
  cut : ∀ n d, Prefix p c n d →
    Ready p i xs d ∧ ∃ g, Makoto.S1.Run (translate p xs) (execute p i xs) c d .cut g ∧ g
  stepOK : ∀ n d l t, Prefix p c n d → step p d = some (l,t) →
    Machine.Valid p l ∧ Shorter p t d
  all : ∀ d x g, Makoto.S1.Run (translate p xs) (execute p i xs) c d x g →
    g ∧ (x = .cut ∨ ∃ v, x = .ret v ∧ Post p i xs d v)
  outcome : ∃ u v g, Machine.Total p c u ∧
    Makoto.S1.Run (translate p xs) (execute p i xs) c ⟨[],u⟩ (.ret v) g ∧
    g ∧ Post p i xs ⟨[],u⟩ v ∧
    ∀ d x, Observed p i c d x → x ≠ .cut → d = ⟨[],u⟩ ∧ x = .ret v

theorem safety (h : Makoto.S1.Correct (translate p xs)) (start : Begins p i xs c) :
    Strong p i xs c := by
  obtain ⟨u,n,fin,post⟩ := readyAt h start
  have progress := Machine.progress (show Safe p u c from ⟨n,fin⟩)
  have safe := h.safe i c start
  obtain ⟨tree,d,v,g,r,ok,q⟩ := h.total i c start rfl
  refine ⟨tree,Machine.bounded progress,?_,?_,safe,?_⟩
  · intro m t path
    obtain ⟨k,_,rest⟩ := Machine.consume fin path
    obtain ⟨g,s⟩ := (observe p xs i c t .cut).mpr ⟨⟨_,path⟩,trivial⟩
    exact ⟨⟨u,k,rest,post⟩,g,s,(safe _ _ _ s).1⟩
  · intro m d label t path edge
    obtain ⟨_,_,rest⟩ := Machine.consume fin path
    cases rest with
    | halted => contradiction
    | next actual valid next =>
      cases Option.some.inj (actual.symm.trans edge)
      exact ⟨valid,⟨_,edge⟩,_,_,next⟩
  · have ended := (observe p xs i c d (.ret v)).mp ⟨_,r⟩
    obtain ⟨⟨_,path⟩,empty,rfl⟩ := ended
    cases Machine.terminal progress path (halted empty)
    refine ⟨_,_,_,progress,r,ok,q,?_⟩
    intro d x view proper
    obtain ⟨g,run⟩ := (observe p xs i c d x).mpr view
    obtain ⟨v,rfl,_⟩ := (safe _ _ _ run).2.resolve_left proper
    obtain ⟨⟨_,path⟩,empty,rfl⟩ := view
    cases Machine.terminal progress path (halted empty)
    exact ⟨rfl,rfl⟩

theorem iffStrong (p : Schema.Program) (xs : List Int) :
    AllGoals (translate p xs) ↔ ∀ i c, Begins p i xs c → Strong p i xs c := by
  refine ⟨fun g _ _ pre => safety (Makoto.S1.sound g) pre,fun h => (obligations p xs).mpr ?_⟩
  intro i c pre
  exact ((h i c pre).cut _ _ .nil).1

#print axioms exactness
#print axioms safety
#print axioms iffStrong
end Makoto.S1.CoreVC.Native.OpenCore
