import HostHeapStoragePrimitive

/-! Storage labels hold at each ordinary continuation and pending
    jump. A return site requires no further vector operation. -/
namespace Makoto.S1.HostReserve.StaticBox.Lap.Nested.Storage
open Early (Fits Exits Back)
open Unwind (Jump Result Scan merged joined result Allowed)
open StaticVec (label)
open Schema Raw Full HostLive HostBox
open Across (point put path Cost)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable {obs : Obs}

def Keep (j : Job obs) (a : Static.Out) (k : Spine Window) (P : Post obs) : Post obs :=
  fun z h t => Named t ∧ Unwind.Result j a k P z h t

def Runs (n : Nat) (j : Job obs) (st : Static.St) (xs : Block) (a : Static.Out) :=
  ∀ {s tick x k rest d}, d ≤ n → Named s → Ready j st s → machine.rest x = xs ++ rest →
    j.saved.length + 1 + d ≤ j.b.depth → Room j tick s d →
    Early.Reach j d tick (.block x::k) s (Keep j a k (Exits j a.next k rest))

def Sound (n : Nat) (j : Job obs) (visit : Unwind.Scan) :=
  ∀ {st code a}, visit st code = some a → Runs n j st code a

variable {j : Job obs} {st u v : Static.St} {k m h : Spine Window}
    {s t r : Memory obs} {tick at' n d i : Nat} {l : Raw.Loop}
    {a b : Static.Out} {xs ys rest : Block} {x : Window}

theorem empty : Runs n j st [] ⟨some st,[]⟩ := by
  intro s tick x k rest d _ names ready pos _ room
  exact Early.Reach.here room ⟨names,.inr ⟨x,rfl,pos,st,rfl,ready⟩⟩

theorem early {arg : Option Schema.Operand} {site : Nat} {loc : Span}
    (exit : Across.exit j.p j.f st (.Return arg) = true) :
    Runs n j st [⟨.Return arg,site,loc⟩] ⟨none,[]⟩ := by
  intro s tick x k rest d _ _ ready pos _ room
  exact Reentrant.Reach.here room (.inl ⟨x,k,st,arg,site,loc,rest,rfl,pos,ready,exit⟩)

theorem jump {site : Nat} {loc : Span} (leave : Bool) (depth : Nat) :
    Runs n j st [⟨Unwind.op leave depth,site,loc⟩] ⟨none,[(leave,depth,st)]⟩ := by
  intro s tick x k rest d _ names live pos _ room
  obtain ⟨y,found,_⟩ := Series.head pos
  refine Early.Reach.here room ⟨names,.inl ⟨leave,depth,st,by simp,live,?_⟩⟩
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
  refine Early.Reach.bind (left le names ready pos depth room) ?_
  intro i z h r lt enough post
  obtain ⟨later,post⟩ := post
  rcases post with jump|⟨y,rfl,after,_,eq,live⟩
  · exact Early.Reach.here enough ⟨later,.inl (jump.sub fun _ mem => List.mem_append.mpr (.inl mem))⟩
  cases Option.some.inj (next.symm.trans eq)
  refine Early.Reach.bind (right (by omega) later live after (by omega) enough) ?_
  intro p at' h t _ space more
  obtain ⟨last,more⟩ := more
  rcases more with jump|ok
  · exact Early.Reach.here space ⟨last,.inl (jump.sub fun _ mem => List.mem_append.mpr (.inr mem))⟩
  exact Early.Reach.here space ⟨last,.inr ok⟩

theorem close (run : Runs n j st xs a) (le : d ≤ n) (names : Named s) (ready : Ready j st s)
    (depth : j.saved.length + 1 + d ≤ j.b.depth)
    (room : Room j tick s d) (k : Spine Window) :
    Early.Reach j d tick (.block (machine.start xs)::k) s (Keep j a k (Back j a.next k)) := by
  have start : machine.rest (machine.start xs) = xs ++ [] := by
    rw [List.append_nil];exact machine.init _
  refine Early.Reach.bind (run le names ready start depth room) ?_
  intro i z h r _ space post
  obtain ⟨last,post⟩ := post
  rcases post with jump|⟨y,rfl,done,v,eq,live⟩
  · exact Early.Reach.here space ⟨last,.inl jump⟩
  refine Early.Reach.done (Lap.pop (k := k) done live) rfl ?_ ⟨last,.inr ⟨rfl,v,eq,live⟩⟩
  simp only [Room] at space ⊢
  constructor <;> omega

#print axioms jump
#print axioms thenDo
#print axioms close
end Makoto.S1.HostReserve.StaticBox.Lap.Nested.Storage
