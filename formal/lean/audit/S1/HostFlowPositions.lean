import HostWindowRows

/-! Fetch and preparation at a position in a single activation. -/
namespace Makoto.S1.HostLive.StaticFlow.Sequence
open Schema Raw Full Goal Machine.VC
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

def pos (i : Nat) (x : Window) (n : Nat) (spine : Raw.Spine Window) : Raw.Config Window :=
  ⟨⟨i,.block x :: spine,false,false⟩,[],n⟩

variable {p : Schema.Program} {f : Func} {args : List Full.Value} {spine : Raw.Spine Window}
  {i n len : Nat} {x y : Window} {s : Store} {b : Raw.Budget}
  {w : Effects.World} {obs : Machine.Obs} {input : Calls.Oracle}
  {k : StmtKind} {site : Nat} {sp : Schema.Span} {slots : List Nat}
  {last : Option Nat} {code : Block}

theorem unroll (rest : machine.rest x = ⟨k,site,sp⟩::code) :
    ∃ y, machine.fetch x = some (⟨k,site,sp⟩,y) ∧ machine.rest y = code := by
  have eq := machine.current x
  rw [rest,uncons] at eq
  obtain ⟨⟨a,y⟩,ok,r⟩ := Option.map_eq_some_iff.mp eq
  exact ⟨y,by rw [ok,show a = _ from (Prod.mk.inj r).1],(Prod.mk.inj r).2⟩

theorem time (found : machine.fetch x = some (⟨k,site,sp⟩,y))
    (fresh : spent machine b (pos i x n spine) = false) : n < b.steps := by
  simp [spent,pos,found] at fresh
  omega

theorem checked (selected : selection p slots = true)
    (inv : Inv slots.contains ⟨f,args⟩ p b (pos i x n spine) (Calls.boot f i s b input))
    (found : machine.fetch x = some (⟨k,site,sp⟩,y)) (tag : Machine.marked p k = true)
    (fresh : spent machine b (pos i x n spine) = false) (w : Effects.World) (rs : Machine.Tape obs) :
    ∃ g a, Machine.check p (Calls.boot f i s b input) k = some (g,a) := by
  have progress := advance (f := f) (closedCalls selected) inv fresh w rs
  cases pass : Machine.check p (Calls.boot f i s b input) k with
  | some pair => exact ⟨pair.1,pair.2,rfl⟩
  | none =>
    simp only [pos,effectAt,found] at progress
    simp [Machine.perform,Machine.engine,tag,pass,Checked,Static.Named] at progress

end Makoto.S1.HostLive.StaticFlow.Sequence
