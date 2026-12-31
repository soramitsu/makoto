import HostHeapBorrowBoundary

/-! A return may be reached from any depth of a branch or a loop.
    Preserve the active store invariant at the return itself so a
    suspended caller can use the received data. -/
namespace Makoto.S1.HostReserve.StaticBox.Lap.Nested.Borrow
open Early (Fits Exits Back)
open Unwind (Jump Result Scan merged joined result Allowed)
open Storage (Named Valid Keep)
open StaticVec (label)
open Schema Raw Full HostLive HostBox
open Across (point put path Cost)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
open Layer (Kept)

def Departure {obs : Obs} (j : Job obs) : Post obs :=
  fun z h t => Named t ∧ Early.ReturnAt j z h t

def Reach {obs : Obs} (j : Job obs) (n tick : Nat) (k : Spine Window) (s : Memory obs)
    (P : Post obs) : Prop :=
  Reentrant.Reach j n tick k s (fun z h r => Departure j z h r ∨ P z h r)

variable {obs : Obs} {j : Job obs} {k m : Spine Window} {s t : Memory obs}
    {tick at' n i : Nat} {P Q : Post obs}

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

theorem Reach.before {P : Post obs} (ran : j.path 1 tick k s at' m t)
    (kept : Kept s t) (tail : Reach j (n-1) at' m t P) : Reach j n tick k s P := by
  cases n
  · exact Reach.zero
  exact Reach.one ran kept tail

def Runs (n : Nat) (j : Job obs) (st : Static.St) (xs : Block) (a : Static.Out) :=
  ∀ {s tick x k rest d}, d ≤ n → Named s → Ready j st s → machine.rest x = xs ++ rest →
    j.saved.length + 1 + d ≤ j.b.depth → Room j tick s d →
    Reach j d tick (.block x::k) s (Keep j a k (Exits j a.next k rest))

def Sound (n : Nat) (j : Job obs) (visit : Unwind.Scan) :=
  ∀ {st code a}, visit st code = some a → Runs n j st code a

variable {j : Job obs} {st u v : Static.St} {k m h : Spine Window}
    {s t r : Memory obs} {tick at' n d i : Nat} {l : Raw.Loop}
    {a b : Static.Out} {xs ys rest : Block} {x : Window}

theorem empty : Runs n j st [] ⟨some st,[]⟩ := by
  intro s tick x k rest d _ names ready pos _ room
  exact Reach.here room ⟨names,.inr ⟨x,rfl,pos,st,rfl,ready⟩⟩

theorem early {arg : Option Schema.Operand} {site : Nat} {loc : Span}
    (exit : Across.exit j.p j.f st (.Return arg) = true) :
    Runs n j st [⟨.Return arg,site,loc⟩] ⟨none,[]⟩ := by
  intro s tick x k rest d _ names ready pos _ room
  exact Reentrant.Reach.here room (.inl ⟨names,x,k,st,arg,site,loc,rest,rfl,pos,ready,exit⟩)

theorem jump {site : Nat} {loc : Span} (leave : Bool) (depth : Nat) :
    Runs n j st [⟨Unwind.op leave depth,site,loc⟩] ⟨none,[(leave,depth,st)]⟩ := by
  intro s tick x k rest d _ names live pos _ room
  obtain ⟨y,found,_⟩ := Series.head pos
  refine Reach.here room ⟨names,.inl ⟨leave,depth,st,by simp,live,?_⟩⟩
  intro target eq time
  apply advance (mark := if leave then .brk else .cont) (a := {}) live
  · rw [effectAt,found]
    cases leave
    · change HostBox.ordinary s (Machine.ordinary s.host
        (Calls.perform j.p s.host.calls (.Continue depth))) = _
      simp only [Calls.perform,live.frame.active,must,bind,Except.bind]
      rfl
    change HostBox.ordinary s (Machine.ordinary s.host
      (Calls.perform j.p s.host.calls (.Break depth))) = _
    simp only [Calls.perform,live.frame.active,must,bind,Except.bind]
    rfl
  rw [Static.fetched' (k := k) rfl found time rfl]
  cases leave <;> simp [Unwind.op,Raw.plan,Raw.act,Raw.unwind,eq,Job.cfg,Raw.moving] <;> rfl

theorem thenDo (left : Runs n j st xs a) (next : a.next = some u) (right : Runs n j u ys b) :
    Runs n j st (xs ++ ys) ⟨b.next,a.exits ++ b.exits⟩ := by
  intro s tick x k rest d le names ready pos depth room
  rw [List.append_assoc] at pos
  refine Reach.bind (left le names ready pos depth room) ?_
  intro i z h r lt enough post
  obtain ⟨later,post⟩ := post
  rcases post with jump|⟨y,rfl,after,_,eq,live⟩
  · exact Reach.here enough ⟨later,.inl (jump.sub fun _ mem => List.mem_append.mpr (.inl mem))⟩
  cases Option.some.inj (next.symm.trans eq)
  refine Reach.bind (right (by omega) later live after (by omega) enough) ?_
  intro p at' h t _ space more
  obtain ⟨last,more⟩ := more
  rcases more with jump|ok
  · exact Reach.here space ⟨last,.inl (jump.sub fun _ mem => List.mem_append.mpr (.inr mem))⟩
  exact Reach.here space ⟨last,.inr ok⟩

theorem close (run : Runs n j st xs a) (le : d ≤ n) (names : Named s) (ready : Ready j st s)
    (depth : j.saved.length + 1 + d ≤ j.b.depth)
    (room : Room j tick s d) (k : Spine Window) :
    Reach j d tick (.block (machine.start xs)::k) s (Keep j a k (Back j a.next k)) := by
  have start : machine.rest (machine.start xs) = xs ++ [] := by
    rw [List.append_nil];exact machine.init _
  refine Reach.bind (run le names ready start depth room) ?_
  intro i z h r _ space post
  obtain ⟨last,post⟩ := post
  rcases post with jump|⟨y,rfl,done,v,eq,live⟩
  · exact Reach.here space ⟨last,.inl jump⟩
  refine Reach.done (Lap.pop (k := k) done live) rfl ?_ ⟨last,.inr ⟨rfl,v,eq,live⟩⟩
  simp only [Room] at space ⊢
  constructor <;> omega

#print axioms jump
#print axioms thenDo
#print axioms close

theorem primitive {op : StmtKind} {site : Nat} {loc : Span} (ok : Storage.simple j.p j.f st op = some u) :
    Runs n j st [⟨op,site,loc⟩] ⟨some u,[]⟩ := by
  intro s tick x k rest d le names ready pos depth room
  cases d
  · exact Reach.zero
  rename_i d
  obtain ⟨time,stock⟩ := room
  obtain ⟨y,found,after⟩ := Series.head pos
  obtain ⟨t,ran,frame,fixed,valid,cost,plan⟩ :=
    Storage.effect (site := site) (loc := loc) ready names (by omega) ok
  have live : Ready j u (commit s t) :=
    ⟨ready.declared,⟨ready.active.fn,ready.active.views,ready.active.back⟩,frame,
      ready.sized.fixed fixed,ready.aligned⟩
  have one : j.path 1 tick (.block x::k) s (tick+1) (.block y::k) (commit s t) := by
    apply advance (mark := .next) (a := {}) live
    · rw [effectAt,found];exact ran
    rw [Static.fetched' (k := k) rfl found (by change tick < j.b.steps;omega) rfl,plan]
    rfl
  refine Reach.one one rfl (Reach.here ?_ ⟨valid,.inr ⟨y,rfl,after,u,rfl,live⟩⟩)
  change tick+1+d ≤ j.b.steps ∧ d ≤ t.stock.length
  constructor <;> omega


theorem completed (run : Runs n j st xs ⟨none,[]⟩) (le : d ≤ n) (names : Named s)
    (ready : Ready j st s)
    (cap : j.saved.length + 1 + d ≤ j.b.depth) (room : Room j tick s d) :
    Reentrant.Reach j d tick [.block (machine.start xs)] s (Departure j) := by
  have start : machine.rest (machine.start xs) = xs ++ [] := by
    rw [List.append_nil];exact machine.init _
  refine Reentrant.Reach.bind (run (k := []) le names ready start cap room) ?_
  intro i z h r _ space post
  rcases post with ret|⟨_,normal⟩
  · exact Reentrant.Reach.here space ret
  rcases normal with ⟨_,_,_,impossible,_⟩|⟨_,_,_,_,impossible,_⟩ <;> contradiction


theorem exhausted : Runs 0 j st xs a := by
  intro s tick x k rest d le _ _ _ _ _
  cases Nat.eq_zero_of_le_zero le
  exact Reach.zero

#print axioms Reach.bind
#print axioms primitive
#print axioms completed
end Makoto.S1.HostReserve.StaticBox.Lap.Nested.Borrow
