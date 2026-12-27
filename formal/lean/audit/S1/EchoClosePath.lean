import EchoCloseWake
import EchoFixedBytes

/-! Replay each branch on the original instruction window. The budget is
    for this suffix alone. Tick zero denotes arrival at statement 50. -/
namespace Makoto.S1.EchoClose
open Schema Raw HostLive FixedSlots
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

def stays (e : Event Window) : Bool :=
  match e.status,e.mark with
  | .running,.next | .running,.enter | .running,.pop => true
  | _,_ => false

def returned (e : Event Window) : Bool :=
  match e.status,e.mark with
  | .returned,.ret => true
  | _,_ => false

def path (p : Schema.Program) (f : Func) (b : Budget) :
    Config Window → List Advice → Option (List Nat × Nat)
  | _,[] => none
  | c,[a] =>
    let e := Raw.step machine p b a c
    if returned e then some ([],e.state.ticks) else none
  | c,a::a'::rest =>
    let e := Raw.step machine p b a c
    if stays e then
      (path p f b e.state (a'::rest)).map fun x =>
        ((pending f c.live.stack).toList ++ x.1, x.2)
    else none

variable {p : Schema.Program} {f : Func} {b : Budget} {c : Config Window}
  {choices : List Advice} {drops : List Nat} {ticks : Nat} {code : Raw.Block}

private theorem resumes {e : Event Window} (go : stays e = true) :
    resume e = some e.state.live.stack := by
  unfold stays at go
  split at go <;> try contradiction
  all_goals simp [resume, *]

private theorem ends {e : Event Window} (go : returned e = true) :
    ended e = true := by
  unfold returned at go
  split at go <;> try contradiction
  simp [ended, *]

theorem accounted (run : path p f b c choices = some (drops,ticks)) :
    Drops p f c.live.stack drops := by
  induction choices generalizing c drops with
  | nil => contradiction
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [path] at run
      split at run <;> try contradiction
      cases run
      exact .done (c := c) (b := b) (a := a) (ends (by assumption))
    | cons a' tail =>
      simp only [path] at run
      split at run <;> try contradiction
      obtain ⟨⟨xs,n⟩,tailRun,eq⟩ := Option.map_eq_some_iff.mp run
      cases eq
      exact .next (c := c) (b := b) (a := a) (resumes (by assumption)) (ih tailRun)

def atExit (code : Raw.Block) : Config Window := ⟨⟨7,[.block ⟨code,4⟩],false,false⟩,[],0⟩

def choicesFor (wake : Bool) : List Advice :=
  List.replicate 5 ({} : Advice) ++ [{condition := wake}] ++ List.replicate (if wake then 5 else 4) ({} : Advice)

def cost (wake : Bool) : Nat := if wake then 10 else 9

def walk (p : Schema.Program) (f : Func) (code : Raw.Block) (wake : Bool) : Bool :=
  decide (path p f ⟨cost wake,1⟩ (atExit code) (choicesFor wake) = some ([2,1],cost wake))

structure Control (p : Schema.Program) (f : Func) (code : Raw.Block) : Prop where
  tracked : closes p f (roots f) (code.drop 4) = true
  ran : ∀ wake, path p f ⟨cost wake,1⟩ (atExit code) (choicesFor wake) = some ([2,1],cost wake)
  drops : Drops p f (atExit code).live.stack [2,1]
  once : ∀ {α : Type} (s : Table α), Supports (roots f) s →
    [2,1].Nodup ∧ ∀ i, i ∈ ([2,1] : List Nat) ↔ (s i).isSome = true

theorem replay (tracked : closes p f (roots f) (code.drop 4) = true)
    (yes : walk p f code true = true) (no : walk p f code false = true) :
    Control p f code := by
  have pathOn := of_decide_eq_true yes
  have proof := accounted pathOn
  refine ⟨tracked,fun wake => ?_,proof,fun {_} s valid => ?_⟩
  · cases wake
    · exact of_decide_eq_true no
    · exact pathOn
  · exact FixedSlots.accounted ⟨roots f,.bottom tracked,valid⟩ proof

#print axioms replay
end Makoto.S1.EchoClose
