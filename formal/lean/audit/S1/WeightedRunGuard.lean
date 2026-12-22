import WeightedRunCode

/-! All reached loads read the same live arrays, even when two leaves
use exactly the same root and index. At a join we need safety of the
right operand only on the path that actually reaches it. -/
namespace Makoto.S1.Weighted
open Forest (Roots State Delta)
open Grid (Counters)

variable {s : Frame} {a : Roots} {ns : List Nat} {src dst last sum : Nat}

private theorem use_flag (site dst : Nat) {b : Bool} (slot : s src = some (.scalar (.flag b))) :
    execute ⟨6,site⟩ s (.bind dst (.use (.copy src))) =
      .ok (setSlot s dst (some (.scalar (.flag b)))) := by
  simp [execute,eval,operand,readSlot,slot,Value.allowed,guard,need,Bind.bind,Except.bind]
  rfl

private theorem negate (site dst : Nat) {b : Bool} (slot : s src = some (.scalar (.flag b))) :
    execute ⟨6,site⟩ s (.bind dst (.unary .not (.copy src))) =
      .ok (setSlot s dst (some (.scalar (.flag (!b))))) := by
  simp [execute,eval,operand,readSlot,slot,Value.allowed,guard,need,Bind.bind,Except.bind]
  rfl

private theorem compare (site : Nat) (op : Cmp) {y z : Int}
    (left : s (dst+2) = some (.num .u8 y)) (right : s (dst+5) = some (.num .u8 z)) :
    execute ⟨6,site⟩ s (.bind (dst+6) (.binary op.binary (.copy (dst+2)) (.copy (dst+5)))) =
      .ok (setSlot s (dst+6) (some (.scalar (.flag (op.test y z))))) := by
  have l : operand s (.copy (dst+2)) = some (.num .u8 y,s) := by
    simp [operand,readSlot,left,Value.num,Value.allowed,guard]
  have r : operand s (.copy (dst+5)) = some (.num .u8 z,s) := by
    simp [operand,readSlot,right,Value.num,Value.allowed,guard]
  simp only [execute,eval,l,r,need,Bind.bind,Except.bind]
  cases op <;> rfl

theorem Guard.run_ok (g : Guard) (site : Nat)
    (base : State ns s a) (idx : Counters s src last sum)
    (far : ns.length ≤ src) (early : src+6 < dst) (tiny : ∀ z ∈ ns, z ≤ 65535)
    (ord : g.Bounded ns.length) (safe : g.Safe ns last sum a) :
    ∃ t, g.run site src dst s = some t ∧ State ns t a ∧
      t (dst+g.result) = some (.scalar (.flag (g.eval last sum a))) ∧
      Delta ns.length dst (dst+g.slots) s t := by
  induction g generalizing site dst s with
  | cmp l r op =>
    rw [Bounded] at ord
    rw [Safe] at safe
    obtain ⟨t,readL,stored,x,d⟩ := Nest.Load.read_ok (dst := dst) site base idx far early
      tiny ord.1 safe.1
    obtain ⟨u,readR,fixed,y,e⟩ := Nest.Load.read_ok (dst := dst+3) (site+3) stored
      (idx.keep d far early) far (by omega) tiny ord.2 safe.2
    have test := compare (dst := dst) (site+6) op ((e.off _ (by omega) (by omega)).trans x) y
    let v := setSlot u (dst+6) (some (.scalar (.flag (op.value l r last sum a))))
    simp only [slots,result,eval]
    refine ⟨v,?_,fixed.slot _ (by omega),if_pos rfl,?_⟩
    · simp only [run,readL,readR,test,Except.toOption,Bind.bind,Option.bind]
      rfl
    exact (d.widen (by omega) (by omega)).trans ((e.widen (by omega) (by omega)).trans
      (Delta.slot u _ (by omega) (by omega)))
  | neg p ih =>
    obtain ⟨t,done,state,flag,d⟩ := ih site base idx early ord safe
    let v := setSlot t (dst+p.slots) (some (.scalar (.flag (!p.eval last sum a))))
    simp only [slots,result,eval]
    refine ⟨v,?_,state.slot _ (by omega),if_pos rfl,(d.widen (by omega) (by omega)).trans
      (Delta.slot t _ (by omega) (by omega))⟩
    simp only [run,done,negate _ _ flag,Except.toOption,Bind.bind,Option.bind]
    rfl
  | join either p q left right =>
    rw [Bounded] at ord
    rw [Safe] at safe
    obtain ⟨t,done,state,flag,d⟩ := left site base idx early ord.1 safe.1
    have test := Dynamic.flagAt_ok (site := site+p.sites) flag
    simp only [slots,result,eval]
    by_cases skip : p.eval last sum a = either
    · let v := setSlot t (dst+p.slots) (some (.scalar (.flag either)))
      rw [if_pos skip]
      refine ⟨v,?_,state.slot _ (by omega),if_pos rfl,(d.widen (by omega) (by omega)).trans
        (Delta.slot t _ (by omega) (by omega))⟩
      simp only [run,done,test,if_pos skip,Except.toOption,Bind.bind,Option.bind]
      rfl
    let rhs := if either then site+p.sites+2 else site+p.sites+1
    obtain ⟨u,second,store,out,e⟩ := right (dst := dst+p.slots+1) rhs state (idx.keep d far early)
      (by omega) ord.2 (safe.2 skip)
    let v := setSlot u (dst+p.slots) (some (.scalar (.flag (q.eval last sum a))))
    rw [if_neg skip]
    refine ⟨v,?_,store.slot _ (by omega),if_pos rfl,(d.widen (by omega) (by omega)).trans
      ((e.widen (by omega) (by omega)).trans (Delta.slot u _ (by omega) (by omega)))⟩
    unfold rhs at second
    simp only [run,done,test,if_neg skip,second,use_flag _ _ out,Except.toOption,Bind.bind,Option.bind]
    rfl

theorem Shape.test_ok {q : Shape} (bounded : q.Bounded)
    (fit : q.guard.Safe q.sizes last sum a) (base : State q.sizes s a)
    (idx : Counters s (q.sizes.length+7*q.layers.length-3) last sum) :
    let dst := q.sizes.length+7*q.layers.length+4
    ∃ t, q.test s = some (q.takeYes last sum a,t) ∧ State q.sizes t a ∧
      Delta q.sizes.length dst (dst+q.guard.slots) s t := by
  let site := 1+9*q.layers.length
  have pos := List.length_pos_iff.mpr bounded.2.2.2.1
  obtain ⟨t,done,stored,flag,d⟩ := q.guard.run_ok (dst := q.sizes.length+7*q.layers.length+4)
    site base idx (by omega) (by omega) bounded.1 bounded.2.2.2.2.2.1 fit
  have take := Dynamic.flagAt_ok (site := site+q.guard.sites) flag
  dsimp only [site] at done take
  refine ⟨t,?_,stored,d⟩
  simp only [test,takeYes,done,take,Except.toOption,Bind.bind,Option.bind]
  rfl

end Makoto.S1.Weighted
