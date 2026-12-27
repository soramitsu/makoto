import EchoStartCode

/-! Concrete control on the worker window including the actual branch,
    one administrative block pop and the exit at capacity. -/

namespace Makoto.S1.Raw.Full.Goal.EchoStart
open Schema HostLive HostBuffers EchoReceive
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

abbrev Saved := List (Raw.Frame Window)

def cursor (saved : Saved) (ticks : Nat) (stack : Spine Window) : Raw.Config Window :=
  ⟨⟨7,stack,false,false⟩,saved,ticks⟩

def Body.outside (b : Body) : Spine Window := [.block ⟨b.code,4⟩]
def Body.top (b : Body) (first : Bool) : Spine Window :=
  .loop b.loop.raw .top first :: b.outside
def Body.inside (b : Body) (pc : Nat) : Spine Window :=
  .block ⟨b.loop.body,pc⟩ :: .loop b.loop.raw .body false :: b.outside

def run (p : Schema.Program) (budget : Budget) : List Advice →
    Raw.Config Window → Option (Raw.Config Window)
  | [],c => some c
  | a::as,c =>
    let e := Raw.step machine p budget a c
    match e.status with
    | .running => run p budget as e.state
    | _ => none

def headChoices (yes : Bool) : List Advice := [{},{},{},{condition := yes}]
def bodyChoices (filled : Bool) : List Advice := [{},{},{},{condition := filled},{}]

variable (p : Schema.Program) (b : Body) (saved : Saved) (first : Bool)
  {fuel : Budget} {ticks : Nat}

theorem initialControl (h : ticks + 4 ≤ fuel.steps) :
    run p fuel [{},{},{},{}] (cursor saved ticks [.block ⟨b.code,0⟩]) =
      some (cursor saved (ticks+4) (b.top true)) := by
  have h1 : ¬ ticks + 1 > fuel.steps := by omega
  have h2 : ¬ ticks + 1 + 1 > fuel.steps := by omega
  have h3 : ¬ ticks + 1 + 1 + 1 > fuel.steps := by omega
  have h4 : ¬ ticks + 1 + 1 + 1 + 1 > fuel.steps := by omega
  simp only [run,cursor,Raw.step,dispatch,machine,Raw.advance,Body.code,Loop.kind,
    List.cons_append,List.nil_append,List.getElem?_cons_zero,List.getElem?_cons_succ,
    Option.map_some,Config.set,Nat.reduceAdd,fetch,Bool.and_false,ite_false,Bool.false_eq_true,h1,h2,h3,h4,plan,atom,act,moving]
  rfl

theorem headControl (yes : Bool) (h : ticks + 2 ≤ fuel.steps) :
    run p fuel (headChoices yes) (cursor saved ticks (b.top first)) =
      some (cursor saved (ticks+2) (if yes then b.inside 0 else b.outside)) := by
  have h1 : ¬ ticks + 1 > fuel.steps := by omega
  have h2 : ¬ ticks + 1 + 1 > fuel.steps := by omega
  simp only [run,cursor,headChoices,Body.top,Loop.raw,Loop.head,Raw.step,dispatch,phaseStep,
    machine,Raw.advance,List.getElem?_cons_zero,List.getElem?_cons_succ,List.getElem?_nil,
    Option.map_some,Option.map_none,Config.set,Nat.reduceAdd,fetch,Bool.and_false,ite_false,
    Bool.false_eq_true,h1,h2,plan,atom,act,moving]
  cases yes <;> rfl

theorem bodyControl (atEnd : Bool) (h : ticks + 4 + (if atEnd then 1 else 0) ≤ fuel.steps) :
    run p fuel (bodyChoices atEnd) (cursor saved ticks (b.inside 0)) =
      some (cursor saved (ticks + 4 + (if atEnd then 1 else 0))
        (if atEnd then b.outside else b.inside 4)) := by
  have h1 : ¬ ticks + 1 > fuel.steps := by omega
  have h2 : ¬ ticks + 1 + 1 > fuel.steps := by omega
  have h3 : ¬ ticks + 1 + 1 + 1 > fuel.steps := by omega
  have h4 : ¬ ticks + 1 + 1 + 1 + 1 > fuel.steps := by omega
  have h5 : atEnd = true → ¬ ticks + 1 + 1 + 1 + 1 + 1 > fuel.steps := by
    intro yes
    rw [if_pos yes] at h
    omega
  simp only [run,cursor,bodyChoices,Body.inside,Loop.body,test,Raw.step,dispatch,machine,
    Raw.advance,List.cons_append,List.nil_append,List.getElem?_cons_zero,List.getElem?_cons_succ,
    Option.map_some,Config.set,Nat.reduceAdd,fetch,Bool.and_false,ite_false,Bool.false_eq_true,
    h1,h2,h3,h4,plan,atom,act,moving]
  cases atEnd
  · rfl
  · simp only [ite_true,List.getElem?_cons_zero,Option.map_some,h5 rfl,ite_false]
    rfl

#print axioms initialControl
#print axioms headControl
#print axioms bodyControl
end Makoto.S1.Raw.Full.Goal.EchoStart
