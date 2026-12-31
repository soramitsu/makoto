import HostHeapNestedScan

/-! A bounded prefix may end inside a callee. Normal continuation
    must restore the exact suspended callers, tape and host world.
    The active store, oracle cursor and stock are allowed to change. -/
namespace Makoto.S1.HostReserve.StaticBox.Lap.Nested.Layer
open Schema Raw Full HostLive HostBox
open Across (point put path Cost)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def Kept {obs : Obs} (s t : Memory obs) : Prop :=
  t.host = {s.host with calls := Machine.put s.host.calls t.host.calls.live.store}

def Reach {obs : Obs} (j : Job obs) (n tick : Nat) (k : Spine Window) (s : Memory obs)
    (P : Post obs) : Prop :=
  (∃ i z t, n ≤ i ∧ path j.p j.root j.b j.oracle i (j.cfg tick k) s z t) ∨
  ∃ i at' m t, j.path i tick k s at' m t ∧ Kept s t ∧ P at' m t

variable {obs : Obs} {j : Job obs} {st u v : Static.St} {k m h : Spine Window}
    {s t r : Memory obs} {tick at' n d extra : Nat} {l : Raw.Loop}
    {a b : Bound} {xs ys rest : Block} {x : Window}
    {P Q : Post obs}

theorem Kept.trans (one : Kept s t) (two : Kept t r) : Kept s r := by
  unfold Kept at one two ⊢
  rw [two,one]
  rfl

theorem Kept.exact (ok : Kept s t) :
    ∃ out next stock, t = commit s ⟨out,next,stock⟩ := by
  obtain ⟨m,i,ids⟩ := t
  exact ⟨m.calls.live.store,i,ids,congrArg (fun x => HostBox.Memory.mk x i ids) ok⟩

theorem Reach.here (ok : P tick k s) : Reach j n tick k s P :=
  .inr ⟨0,tick,k,s,.here ..,rfl,ok⟩

theorem Reach.zero : Reach j 0 tick k s P :=
  .inl ⟨0,_,_,Nat.le_refl _,.here ..⟩

theorem Reach.shorter (ok : Reach j n tick k s P) (le : d ≤ n) :
    Reach j d tick k s P := by
  rcases ok with ⟨i,_,_,long,ran⟩|done
  · exact .inl ⟨_,_,_,Nat.le_trans le long,ran⟩
  exact .inr done

theorem Reach.bind (ok : Reach j n tick k s P)
    (later : ∀ z h r, P z h r → Reach j n z h r Q) :
    Reach j n tick k s Q := by
  rcases ok with pending|⟨i,z,stack,w,ran,first,post⟩
  · exact .inl pending
  rcases later z stack w post with ⟨d,_,_,long,more⟩|⟨d,_,_,_,more,second,done⟩
  · exact .inl ⟨i+d,_,_,by omega,Fork.join ran more⟩
  exact .inr ⟨i+d,_,_,_,Lap.join ran more,first.trans second,done⟩

theorem Reach.prepend (ran : j.path d tick k s at' m t) (kept : Kept s t)
    (later : Reach j n at' m t P) {want : Nat} (le : want ≤ d+n) :
    Reach j want tick k s P := by
  rcases later with ⟨i,_,_,long,tail⟩|⟨i,_,_,_,tail,same,done⟩
  · exact .inl ⟨d+i,_,_,by omega,Fork.join ran tail⟩
  exact .inr ⟨d+i,_,_,_,Lap.join ran tail,kept.trans same,done⟩

theorem Reach.before (ran : j.path d tick k s at' m t) (kept : Kept s t)
    (later : Reach j n at' m t P) : Reach j n tick k s P :=
  Reach.prepend ran kept later (by omega)

theorem Reach.one (ran : j.path 1 tick k s at' m t) (kept : Kept s t)
    (later : Reach j n at' m t P) : Reach j (n+1) tick k s P :=
  Reach.prepend ran kept later (by omega)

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


#print axioms Kept.trans
#print axioms Kept.exact
#print axioms Reach.here
#print axioms Reach.zero
#print axioms Reach.shorter
#print axioms Reach.bind
#print axioms Reach.prepend
#print axioms Reach.before
#print axioms Reach.one
#print axioms empty
#print axioms thenDo
end Makoto.S1.HostReserve.StaticBox.Lap.Nested.Layer
