import HostProjectedRankEvents

/-! The computed price decreases on each live machine transition,
    independently of heap, argument and oracle. A sufficient budget
    therefore excludes fuel, time and depth failures at any live cut. -/
namespace Makoto.S1.HostReserve.Projected.Controls
open Schema Raw Full HostLive HostBox
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g root : Func} {s t : Store} {i j k n fid depth r : Nat}
    {op : StmtKind} {o : Schema.Operand} {c : Config Window} {stack : Spine Window}
    {obs : Machine.Obs} {a : Request obs} {m z : HostBox.Memory obs} {d : HostBox.Change obs}
    {ids : List Nat} {hint : Option Nat} {args : List Arg} {oracle : Heap.Oracle}

variable {b : Budget} {used fuel : Nat} {tgt : Config Window}

structure Room (b : Budget) (fuel : Nat) (c : Config Window) (r : Nat) : Prop where
  work : r ≤ fuel
  time : c.ticks + r ≤ b.steps
  stack : c.saved.length + r < b.depth

theorem Room.paid (h : Room b fuel c r) (pos : 0 < r) :
    spent machine b c = false := by
  have time := h.time
  have free : ¬b.steps ≤ c.ticks := by omega
  unfold spent
  split <;> simp [free]

theorem down (ok : price p (n+1) c hint = some r)
    (space : Room a.budget fuel c r)
    (held : Holds m.host.calls.live.store hint)
    (go : Go machine (engine obs a.oracle) p root a.budget c m d) :
    let e := Raw.step machine p a.budget d.advice c
    let mark := carry p hint c.live.stack
    Holds d.data.host.calls.live.store mark ∧
    ∃ k, k < r ∧ price p n e.state mark = some k ∧ Room a.budget (fuel-1) e.state k := by
  obtain ⟨pos,possible⟩ := positive ok
  obtain ⟨after,b,selected,event⟩ := events held go.1 possible
  obtain ⟨f,t,z⟩ := space
  have same : Raw.step machine p a.budget d.advice c = next p c b :=
    (fits (by omega) (by omega)).trans event
  have run : (next p c b).status = .running := by rw [← same]; exact go.2.2.1
  obtain ⟨k,child,lt⟩ := decreases ok selected run
  rw [← same] at child
  obtain ⟨one,two⟩ := size p c a.budget d.advice
  exact ⟨after,k,lt,child,by constructor <;> omega⟩

theorem live (ok : price p n c hint = some r) (space : Room a.budget fuel c r)
    (held : Holds m.host.calls.live.store hint)
    (path : Live machine (engine obs a.oracle) p root a.budget used c m tgt z) :
    used < r ∧ used < fuel ∧ spent machine a.budget tgt = false ∧
      tgt.saved.length + 1 < a.budget.depth := by
  induction path generalizing n r fuel hint with
  | here =>
    have pos := (positive ok).1
    have paid := space.paid pos
    obtain ⟨work,_,stack⟩ := space
    exact ⟨pos,by omega,paid,by omega⟩
  | more go _ ih =>
    cases n
    · contradiction
    obtain ⟨after,k,less,pass,room⟩ := down ok space held go
    obtain ⟨bound,_,paid,depth⟩ := ih pass room after
    have work := space.work
    exact ⟨by omega,by omega,paid,depth⟩

#print axioms Room.paid
#print axioms down
#print axioms live
end Makoto.S1.HostReserve.Projected.Controls
