import HostHeapReentrantPath

/-! Distinguish a checked return site from ordinary fallthrough.
    Either may occur before the horizon. Only a live fallthrough
    participates in a join or a further block. -/
namespace Makoto.S1.HostReserve.StaticBox.Lap.Nested.Early
open Layer (Kept)
open Schema Raw Full HostLive HostBox
open Across (point put path Cost)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def ReturnAt {obs : Obs} (j : Job obs) : Post obs :=
  fun _ m s => ∃ x k st arg site loc rest,
    m = .block x::k ∧ machine.rest x = [⟨.Return arg,site,loc⟩] ++ rest ∧ Ready j st s ∧
    Across.exit j.p j.f st (.Return arg) = true

def Reach {obs : Obs} (j : Job obs) (n tick : Nat) (k : Spine Window) (s : Memory obs)
    (P : Post obs) : Prop :=
  Reentrant.Reach j n tick k s (fun z h r => ReturnAt j z h r ∨ P z h r)

variable {obs : Obs} {j : Job obs} {st u v : Static.St} {k m h : Spine Window}
    {s t r : Memory obs} {tick at' n d i : Nat} {l : Raw.Loop}
    {a b : Option Static.St} {xs ys rest : Block} {x : Window}
    {P Q : Post obs}

theorem Reach.zero : Reach j 0 tick k s P := Reentrant.Reach.zero

theorem Reach.done (ran : j.path i tick k s at' m t) (kept : Kept s t)
    (room : Room j at' t (n-i)) (ok : P at' m t) : Reach j n tick k s P :=
  Reentrant.Reach.done ran kept room (.inr ok)

theorem Reach.here (room : Room j tick s n) (ok : P tick k s) : Reach j n tick k s P :=
  Reentrant.Reach.here room (.inr ok)

theorem Reach.bind (ok : Reach j n tick k s P)
    (later : ∀ i z h r, i < n → Room j z r (n-i) → P z h r → Reach j (n-i) z h r Q) :
    Reach j n tick k s Q := by
  refine Reentrant.Reach.bind ok ?_
  intro i z h r lt room result
  rcases result with ret|step
  · exact Reentrant.Reach.here room (.inl ret)
  exact later i z h r lt room step

theorem Reach.one (ran : j.path 1 tick k s at' m t) (kept : Kept s t)
    (later : Reach j n at' m t P) : Reach j (n+1) tick k s P :=
  Reentrant.Reach.one ran kept later

def Fits (j : Job obs) (a : Option Static.St) (s : Memory obs) :=
  ∃ v, a = some v ∧ Ready j v s

def Exits (j : Job obs) (a : Option Static.St) (k : Spine Window) (rest : Block) : Post obs :=
  fun _ m s => ∃ x, m = .block x::k ∧ machine.rest x = rest ∧ Fits j a s

def Back (j : Job obs) (a : Option Static.St) (k : Spine Window) : Post obs :=
  fun _ m s => m = k ∧ Fits j a s

def Runs (n : Nat) (j : Job obs) (st : Static.St) (xs : Block) (a : Option Static.St) :=
  ∀ {s tick x k rest d}, d ≤ n → Ready j st s → machine.rest x = xs ++ rest →
    j.saved.length + 1 + d ≤ j.b.depth → Room j tick s d →
    Reach j d tick (.block x::k) s (Exits j a k rest)

theorem exhausted : Runs 0 j st xs a := by
  intro s tick x k rest d le _ _ _ _
  cases Nat.eq_zero_of_le_zero le
  exact Reach.zero

theorem empty : Runs n j st [] (some st) := by
  intro s tick x k rest d _ ready pos _ room
  exact Reach.here room ⟨x,rfl,pos,st,rfl,ready⟩

theorem early {arg : Option Schema.Operand} {site : Nat} {loc : Span}
    (exit : Across.exit j.p j.f st (.Return arg) = true) :
    Runs n j st [⟨.Return arg,site,loc⟩] none := by
  intro s tick x k rest d _ ready pos _ room
  exact Reentrant.Reach.here room (.inl ⟨x,k,st,arg,site,loc,rest,rfl,pos,ready,exit⟩)

theorem thenDo (left : Runs n j st xs (some u)) (right : Runs n j u ys b) :
    Runs n j st (xs ++ ys) b := by
  intro s tick x k rest d le ready pos depth room
  rw [List.append_assoc] at pos
  refine Reach.bind (left le ready pos depth room) ?_
  rintro i z h r lt enough ⟨y,rfl,after,_,eq,live⟩
  cases eq
  exact right (by omega) live after (by omega) enough

theorem close (run : Runs n j st xs a) (le : d ≤ n) (ready : Ready j st s)
    (depth : j.saved.length + 1 + d ≤ j.b.depth)
    (room : Room j tick s d) (k : Spine Window) :
    Reach j d tick (.block (machine.start xs)::k) s (Back j a k) := by
  have start : machine.rest (machine.start xs) = xs ++ [] := by
    rw [List.append_nil];exact machine.init _
  refine Reach.bind (run le ready start depth room) ?_
  rintro i z h r lt space ⟨y,rfl,done,v,eq,live⟩
  refine Reach.done (Lap.pop (k := k) done live) rfl ?_ ⟨rfl,v,eq,live⟩
  simp only [Room] at space ⊢
  constructor <;> omega

theorem completed (run : Runs n j st xs none) (le : d ≤ n) (ready : Ready j st s)
    (depth : j.saved.length + 1 + d ≤ j.b.depth) (room : Room j tick s d) :
    Reentrant.Reach j d tick [.block (machine.start xs)] s (ReturnAt j) := by
  have start : machine.rest (machine.start xs) = xs ++ [] := by
    rw [List.append_nil];exact machine.init _
  refine Reentrant.Reach.bind (run (k := []) le ready start depth room) ?_
  intro i z h r _ space post
  rcases post with ret|⟨_,_,_,_,impossible,_⟩
  · exact Reentrant.Reach.here space ret
  contradiction

#print axioms Reach.bind
#print axioms early
#print axioms thenDo
#print axioms completed
end Makoto.S1.HostReserve.StaticBox.Lap.Nested.Early
