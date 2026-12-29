import HostNestedState

/-! A nested activation retaining its shared views and exclusive returns. -/
namespace Makoto.S1.HostLive.StaticFlow.Sequence.Nested
open Schema Raw Full
set_option autoImplicit false

def lent (outer : List Calls.Act) (dst : Option Nat) (room : Nat) (input : Calls.Oracle)
    (i : Nat) (s : Store) (views : List Nat) (back : Calls.Targets) : Calls.State :=
  ⟨⟨i,s,views,back,dst⟩,input,outer,room⟩

variable {p : Schema.Program} {f entry : Func} {root : Origin}
  {args : List Full.Value} {spine : Raw.Spine Window}
  {saved : List (Raw.Frame Window)} {outer : List Calls.Act} {dst : Option Nat}
  {i n room : Nat} {x y : Window} {s : Store} {b : Raw.Budget}
  {w : Effects.World} {obs : Machine.Obs} {input : Calls.Oracle}
  {k : StmtKind} {site : Nat} {sp : Schema.Span} {slots : List Nat}
  {code : Block} {R : Store → Prop}

variable {views : List Nat} {back : Calls.Targets}

theorem checkedLent (selected : selection p slots = true)
    (inv : Inv slots.contains root p b (pos saved i x n spine) (lent outer dst room input i s views back))
    (found : machine.fetch x = some (⟨k,site,sp⟩,y)) (tag : Machine.marked p k = true)
    (fresh : spent machine b (pos saved i x n spine) = false)
    (w : Effects.World) (rs : Machine.Tape obs) :
    ∃ g a, Machine.check p (lent outer dst room input i s views back) k = some (g,a) := by
  have progress := advance (f := root.fn) (closedCalls selected) inv fresh w rs
  cases pass : Machine.check p (lent outer dst room input i s views back) k with
  | some pair => exact ⟨pair.1,pair.2,rfl⟩
  | none =>
    simp only [pos,effectAt,found] at progress
    simp [Machine.perform,Machine.engine,tag,pass,Checked,Static.Named] at progress

#print axioms checkedLent
end Makoto.S1.HostLive.StaticFlow.Sequence.Nested
