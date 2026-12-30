import HostHeapLayerPath

/-! Every real transition consumes one unit of driver fuel. Charge
    at most one tick and one stock element per unit, retaining the
    exact remaining fuel at each continuation. A prefix may end at
    any frame, including a recursive callee. -/
namespace Makoto.S1.HostReserve.StaticBox.Lap.Nested.Reentrant
open Layer (Kept)
open Schema Raw Full HostLive HostBox
open Across (point put path Cost)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def Reach {obs : Obs} (j : Job obs) (n tick : Nat) (k : Spine Window) (s : Memory obs)
    (P : Post obs) : Prop :=
  (∃ i z t, n ≤ i ∧ path j.p j.root j.b j.oracle i (j.cfg tick k) s z t) ∨
  ∃ i at' m t, i < n ∧ j.path i tick k s at' m t ∧ Kept s t ∧ Room j at' t (n-i) ∧ P at' m t

variable {obs : Obs} {j : Job obs} {st u v : Static.St} {k m h : Spine Window}
    {s t r : Memory obs} {tick at' n d i : Nat} {l : Raw.Loop}
    {a : Bound} {xs ys rest : Block} {x : Window}
    {P Q : Post obs}

theorem Reach.zero : Reach j 0 tick k s P :=
  .inl ⟨0,_,_,Nat.le_refl _,.here ..⟩

theorem Reach.done (ran : j.path i tick k s at' m t) (kept : Kept s t)
    (room : Room j at' t (n-i)) (ok : P at' m t) : Reach j n tick k s P := by
  by_cases short : i < n
  · exact .inr ⟨i,_,_,_,short,ran,kept,room,ok⟩
  exact .inl ⟨i,_,_,by omega,ran⟩

theorem Reach.here (room : Room j tick s n) (ok : P tick k s) : Reach j n tick k s P :=
  Reach.done (.here ..) rfl room ok

theorem Reach.bind (ok : Reach j n tick k s P)
    (later : ∀ i z h r, i < n → Room j z r (n-i) → P z h r → Reach j (n-i) z h r Q) :
    Reach j n tick k s Q := by
  rcases ok with pending|⟨i,z,stack,w,lt,ran,first,rest,post⟩
  · exact .inl pending
  rcases later i z stack w lt rest post with ⟨d,_,_,long,more⟩|⟨d,_,_,_,_,more,second,paid,done⟩
  · exact .inl ⟨i+d,_,_,by omega,Fork.join ran more⟩
  exact Reach.done (Lap.join ran more) (first.trans second) (by rw [← Nat.sub_sub];exact paid) done

theorem Reach.one (ran : j.path 1 tick k s at' m t) (kept : Kept s t)
    (later : Reach j n at' m t P) : Reach j (n+1) tick k s P := by
  rcases later with ⟨i,_,_,long,tail⟩|⟨i,_,_,_,_,tail,same,paid,done⟩
  · exact .inl ⟨1+i,_,_,by omega,Fork.join ran tail⟩
  exact Reach.done (Lap.join ran tail) (kept.trans same)
    (by rw [show n+1-(1+i) = n-i by omega];exact paid) done

def Exits (j : Job obs) (u : Static.St) (k : Spine Window) (rest : Block) : Post obs :=
  fun _ m s => ∃ x, m = .block x::k ∧ machine.rest x = rest ∧ Ready j u s

def Back (j : Job obs) (u : Static.St) (k : Spine Window) : Post obs :=
  fun _ m s => m = k ∧ Ready j u s

def Runs (n : Nat) (j : Job obs) (st : Static.St) (xs : Block) (u : Static.St) :=
  ∀ {s tick x k rest d}, d ≤ n → Ready j st s → machine.rest x = xs ++ rest →
    j.saved.length + 1 + d ≤ j.b.depth → Room j tick s d →
    Reach j d tick (.block x::k) s (Exits j u k rest)

theorem exhausted : Runs 0 j st xs u := by
  intro s tick x k rest d le _ _ _ _
  cases Nat.eq_zero_of_le_zero le
  exact Reach.zero

theorem empty : Runs n j st [] st := by
  intro s tick x k rest d _ ready pos _ room
  exact Reach.here room ⟨x,rfl,pos,ready⟩

theorem thenDo (left : Runs n j st xs u) (right : Runs n j u ys v) :
    Runs n j st (xs ++ ys) v := by
  intro s tick x k rest d le ready pos depth room
  rw [List.append_assoc] at pos
  refine Reach.bind (left le ready pos depth room) ?_
  rintro i z h r lt enough ⟨y,rfl,after,live⟩
  exact right (by omega) live after (by omega) enough

theorem close (run : Runs n j st xs u) (le : d ≤ n) (ready : Ready j st s)
    (depth : j.saved.length + 1 + d ≤ j.b.depth)
    (room : Room j tick s d) (k : Spine Window) :
    Reach j d tick (.block (machine.start xs)::k) s (Back j u k) := by
  have start : machine.rest (machine.start xs) = xs ++ [] := by
    rw [List.append_nil];exact machine.init _
  refine Reach.bind (run le ready start depth room) ?_
  rintro i z h r lt space ⟨y,rfl,done,live⟩
  refine Reach.done (Lap.pop (k := k) done live) rfl ?_ ⟨rfl,live⟩
  simp only [Room] at space ⊢
  constructor <;> omega

#print axioms Reach.bind
#print axioms Reach.one
#print axioms exhausted
#print axioms thenDo
#print axioms close
end Makoto.S1.HostReserve.StaticBox.Lap.Nested.Reentrant
