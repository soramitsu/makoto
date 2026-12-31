import HostHeapLapControl

/-! Compose execution prefixes by their actual number of transitions.
    Reaching the requested horizon suffices even when a nested loop
    never returns. Earlier completion must reach the checked suffix. -/
namespace Makoto.S1.HostReserve.StaticBox.Lap.Nested
open Schema Raw Full HostLive HostBox
open Across (point put path Cost)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

structure Bound where
  work : Nat → Nat
  depth : Nat

def plus (a b : Bound) : Bound :=
  ⟨fun n => a.work n + b.work n, max a.depth b.depth⟩

abbrev Post (obs : Obs) := Nat → Spine Window → Memory obs → Prop

def Room {obs : Obs} (j : Job obs) (tick : Nat) (s : Memory obs) (amount : Nat) : Prop :=
  tick + amount ≤ j.b.steps ∧ amount ≤ s.stock.length

def Reach {obs : Obs} (j : Job obs) (n tick : Nat) (k : Spine Window) (s : Memory obs)
    (P : Post obs) : Prop :=
  ∃ moves z m t, j.path moves tick k s z m t ∧ (moves < n → P z m t)

variable {obs : Obs} {j : Job obs} {st u v : Static.St} {k m h : Spine Window}
    {s t r : Memory obs} {tick at' n d extra : Nat} {l : Raw.Loop}
    {a b : Bound} {xs ys rest : Block} {x : Window}
    {P Q : Post obs}

theorem Reach.here (ok : P tick k s) : Reach j n tick k s P :=
  ⟨0,tick,k,s,.here ..,fun _ => ok⟩

theorem Reach.zero : Reach j 0 tick k s P :=
  ⟨0,tick,k,s,.here ..,fun h => by omega⟩

theorem Reach.shorter (ok : Reach j n tick k s P) (le : d ≤ n) :
    Reach j d tick k s P := by
  obtain ⟨i,z,m,t,ran,endAt⟩ := ok
  exact ⟨_,_,_,_,ran,fun lt => endAt (Nat.lt_of_lt_of_le lt le)⟩

theorem Reach.bind (ok : Reach j n tick k s P)
    (later : ∀ z h r, P z h r → Reach j n z h r Q) :
    Reach j n tick k s Q := by
  obtain ⟨i,z,m,t,ran,endAt⟩ := ok
  by_cases lo : i < n
  · obtain ⟨w,last,k',out,more,done⟩ := later z m t (endAt lo)
    exact ⟨_,_,_,_,Lap.join ran more,fun lt => done (by omega)⟩
  exact ⟨_,_,_,_,ran,fun lt => (lo lt).elim⟩

theorem Reach.before (ran : j.path d tick k s at' m t)
    (later : Reach j n at' m t P) : Reach j n tick k s P := by
  obtain ⟨i,z,w,out,tail,endAt⟩ := later
  exact ⟨_,_,_,_,Lap.join ran tail,fun lt => endAt (by omega)⟩

theorem Reach.one (ran : j.path 1 tick k s at' m t)
    (later : Reach j n at' m t P) : Reach j (n+1) tick k s P := by
  obtain ⟨i,z,w,out,tail,endAt⟩ := later
  exact ⟨_,_,_,_,Lap.join ran tail,fun lt => endAt (by omega)⟩

def Ends (j : Job obs) (u : Static.St) (k : Spine Window) (rest : Block) (extra : Nat) :
    Post obs := fun z h r =>
  ∃ y, h = .block y::k ∧ machine.rest y = rest ∧ Ready j u r ∧ Room j z r extra

def Runs (j : Job obs) (st : Static.St) (xs : Block) (u : Static.St) (a : Bound) :=
  ∀ {s tick x k rest extra n}, Ready j st s → machine.rest x = xs ++ rest →
    j.saved.length + 1 + a.depth ≤ j.b.depth → Room j tick s (a.work n + extra) →
    Reach j n tick (.block x::k) s (Ends j u k rest extra)

theorem empty : Runs j st [] st ⟨fun _ => 0,0⟩ := by
  intro s tick x k rest extra n ready pos _ room
  simp only [Nat.zero_add] at room
  exact Reach.here ⟨x,rfl,pos,ready,room⟩

theorem thenDo (left : Runs j st xs u a) (right : Runs j u ys v b) :
    Runs j st (xs ++ ys) v (plus a b) := by
  intro s tick x k rest extra n ready pos depth room
  simp only [plus] at room depth
  rw [Nat.add_assoc] at room
  rw [List.append_assoc] at pos
  refine Reach.bind (left ready pos (by omega) room) ?_
  rintro z h r ⟨y,rfl,after,live,enough⟩
  exact right live after (by omega) enough

#print axioms Reach.here
#print axioms Reach.zero
#print axioms Reach.shorter
#print axioms Reach.bind
#print axioms Reach.before
#print axioms Reach.one
#print axioms empty
#print axioms thenDo
end Makoto.S1.HostReserve.StaticBox.Lap.Nested
