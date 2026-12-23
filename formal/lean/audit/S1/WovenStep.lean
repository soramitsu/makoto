import WovenGuard

/-! Track each attempted lower index. A refused first allocation can
still be followed by a second one. -/
namespace Makoto.S1.Woven
open Forest (Action Roots State Delta)

def effect (q : Shape) (oracle : Heap.Oracle) (x : Int) : List Nat → Nat → Roots → Roots
  | [],_,a => a
  | k::ks,c,a => effect q oracle x ks (c+1) (if oracle c then change q a k x else a)

def Shape.visit (q : Shape) (oracle : Heap.Oracle) (x bias : Int) (i j c : Nat) (a : Roots) :=
  let k := (place i j bias).toNat
  let b := if oracle c then change q a k x else a
  k :: (if q.take b k then [bias.toNat] else [])

def Shape.body (q : Shape) (first next : Action) : Action := fun s c => do
  let r ← (q.prepare s).toOption
  let (t,d) ← first r c
  let (take,u) ← q.test t
  if take then next u d else return (u,d)

def Shape.runBody (q : Shape) (p : Schema.Program) (oracle : Heap.Oracle) :=
  q.body (attempt q p oracle 16 q.first (q.n+14) (Forest.allocPlan q.n q.first)
    (ScatterMix.plan q.n id q.first))
    (attempt q p oracle (23+q.n) q.second (q.n+15) (Forest.allocPlan q.n q.second)
      (ScatterMix.plan q.n id q.second))

def Free (q : Shape) (s : Frame) :=
  (s q.first = none ∧ s (q.first+1) = none) ∧ s q.second = none ∧ s (q.second+1) = none

def Shape.stopSlot (q : Shape) := ScatterMix.slots q.second q.n

structure Ready (q : Shape) (s : Frame) (a : Roots) (x : Int) : Prop where
  base : State q.sizes s a
  byte : s (q.n+1) = some (.num .u8 x)
  small : Ty.u8.Fits x
  free : Free q s

variable {q : Shape} {s t : Frame} {a : Roots} {x bias : Int} {p : Schema.Program}
  {i j cursor lo hi : Nat} {oracle : Heap.Oracle}

theorem Ready.transfer {roots : Roots} (start : Ready q s a x) (base : State q.sizes t roots)
    (d : Delta q.n lo hi s t) (low : q.n+1 < lo)
    (away : q.first+1 < lo ∨ hi ≤ q.first) (far : q.second+1 < lo ∨ hi ≤ q.second) :
    Ready q t roots x := by
  obtain ⟨⟨f,g⟩,h,k⟩ := start.free
  have l : q.n ≤ q.first := by unfold Shape.first; omega
  have m : q.n ≤ q.second := by unfold Shape.second Shape.flag; omega
  exact ⟨base,(d.off _ (by omega) (by omega)).trans start.byte,start.small,
    ⟨(d.off _ l (by omega)).trans f,(d.off _ (by omega) (by omega)).trans g⟩,
    (d.off _ m (by omega)).trans h,(d.off _ (by omega) (by omega)).trans k⟩

theorem Shape.order (q : Shape) :
    q.n+16 = q.first ∧ q.first+2 ≤ q.flag ∧ q.flag+3 = q.second ∧ q.second+2 ≤ q.stopSlot := by
  unfold stopSlot ScatterMix.slots second flag first
  omega

set_option maxHeartbeats 2000000 in
theorem body_ok (parsed : interpret p = some q) (safe : q.Safe) (lt : i < q.u) (le : j < q.v)
    (ready : Ready q s a x) (l : q.low ≤ bias) (u : bias ≤ q.high)
    (outer : s (q.n+4) = some (.num .usize i)) (inner : s (q.n+7) = some (.num .usize j))
    (arg : s (q.n+3) = some (.num .i64 bias)) :
    let ks := q.visit oracle x bias i j cursor a
    ∃ t, q.runBody p oracle s cursor = some (t,cursor+ks.length) ∧
      Ready q t (effect q oracle x ks cursor a) x ∧ Delta q.n (q.n+10) q.stopSlot s t := by
  obtain ⟨one,two⟩ := Shape.room safe lt le l u
  have b := (checked parsed).2.1
  have order := q.order
  obtain ⟨v,prep,base,k,m,off⟩ := prepare_ok b lt le one two ready.base outer inner arg
  have da : Delta q.n (q.n+10) q.first s v :=
    ⟨fun z _ h => off.off z (by omega) h,fun z _ => off.scalar z (by omega)⟩
  have rv := ready.transfer base da (by omega) (by omega) (by omega)
  obtain ⟨w,first,now,db⟩ := attempt_ok (oracle := oracle) (cursor := cursor) 16 parsed one
    (dst := q.first) (by omega) (by omega) rv.base k rv.byte rv.small rv.free.1
  change Delta q.n (q.first+2) q.flag v w at db
  have rw₁ := rv.transfer now db (by omega) (by omega) (by omega)
  obtain ⟨z,test,post,dc⟩ := test_ok b one now ((db.off _ (by omega) (by omega)).trans k)
  have rz := rw₁.transfer post dc (by omega) (by omega) (by omega)
  have d : Delta q.n (q.n+10) q.stopSlot s z :=
    (da.widen (by omega) (by omega)).trans
      ((db.widen (by omega) (by omega)).trans (dc.widen (by omega) (by omega)))
  let result := if oracle cursor then change q a (place i j bias).toNat x else a
  cases take : q.take result (place i j bias).toNat
  · refine ⟨z,?_,?_,d⟩
    · unfold result at take
      simp only [Shape.runBody,Shape.body,prep,Except.toOption,first,test,Bind.bind,
        Option.bind,Shape.visit,take,Bool.false_eq_true,if_false]
      rfl
    unfold result at take
    simp only [Shape.visit,take,Bool.false_eq_true,if_false,effect]
    exact rz
  have idx := (dc.off (q.n+15) (by omega) (by omega)).trans
    ((db.off _ (by omega) (by omega)).trans m)
  obtain ⟨t,last,final,dd⟩ := attempt_ok (oracle := oracle) (cursor := cursor+1)
    (23+q.n) parsed two (dst := q.second) (by omega) (by omega) rz.base idx rz.byte
    rz.small rz.free.2
  change Delta q.n (q.second+2) q.stopSlot z t at dd
  have rt := rz.transfer final dd (by omega) (by omega) (by omega)
  refine ⟨t,?_,?_,d.trans (dd.widen (by omega) (by omega))⟩
  · unfold result at take
    simp only [Shape.runBody,Shape.body,prep,Except.toOption,first,test,Bind.bind,
      Option.bind,Shape.visit,take,if_true,last]
    rfl
  unfold result at take
  simp only [Shape.visit,take,if_true,effect]
  exact rt

end Makoto.S1.Woven
