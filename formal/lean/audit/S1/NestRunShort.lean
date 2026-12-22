import NestRunGuard

/-! Core writes the joined Boolean either from a constant or from
the second comparison's temporary. The constant path skips both
loads and every index computation of the right-hand side. -/
namespace Makoto.S1.Nest
open Forest (Roots State Delta)
open Grid (Counters)

variable {q : Shape} {s : Frame} {a : Roots} {ns : List Nat}
  {last sum src dst : Nat} {e : Extra}

private theorem copy_flag (site : Nat) {b : Bool} (flag : s (dst+14) = some (.scalar (.flag b))) :
    execute ⟨6,site⟩ s (.bind (dst+7) (.use (.copy (dst+14)))) =
      .ok (setSlot s (dst+7) (some (.scalar (.flag b)))) := by
  simp [execute,eval,operand,readSlot,flag,Value.allowed,guard,need,Bind.bind,Except.bind]
  rfl

private theorem bind_flag (site dst : Nat) (s : Frame) (b : Bool) :
    execute ⟨6,site⟩ s (.bind (dst+7) (.use (.const (.scalar (.flag b))))) =
      .ok (setSlot s (dst+7) (some (.scalar (.flag b)))) := by rfl

theorem Extra.short_ok (site : Nat) (take : Bool) (base : State ns s a)
    (idx : Counters s src last sum) (far : ns.length ≤ src) (early : src+6 < dst)
    (tiny : ∀ z ∈ ns, z ≤ 65535)
    (ordL : e.left.Bounded ns.length) (ordR : e.right.Bounded ns.length)
    (fitL : e.left.Fits ns last sum) (fitR : e.right.Fits ns last sum) :
    ∃ t, e.short site src dst take s = some (e.combine take last sum a,t) ∧
      State ns t a ∧ Delta ns.length (dst+7) (dst+15) s t := by
  have result : e.combine take last sum a = if take = e.either then e.either
      else pairValue e.left e.right e.gt last sum a := by
    cases take <;> cases found : e.either <;> simp [combine,found]
  rw [result]
  by_cases skip : take = e.either
  · let v := setSlot s (dst+7) (some (.scalar (.flag e.either)))
    refine ⟨v,?_,base.slot _ (by omega),Delta.slot s _ (by omega) (by omega)⟩
    simp only [short,if_pos skip,bind_flag,Forest.read_flag,Except.toOption,Bind.bind,Option.bind]
    rfl
  obtain ⟨t,done,stored,flag,d⟩ := pairCode_ok (dst := dst+8) (site+e.rhsOffset) e.gt
    base idx far (by omega) tiny ordL ordR fitL fitR
  let b := pairValue e.left e.right e.gt last sum a
  let v := setSlot t (dst+7) (some (.scalar (.flag b)))
  have copy := copy_flag (dst := dst) (site+e.rhsOffset+7) flag
  refine ⟨v,?_,stored.slot _ (by omega),(d.widen (by omega) (by omega)).trans
    (Delta.slot t _ (by omega) (by omega))⟩
  simp only [short,if_neg skip,done,copy,Forest.read_flag,Except.toOption,Bind.bind,Option.bind]
  rfl

theorem Shape.test_ok (bounded : q.Bounded) (fit : q.Fits last sum) (base : State q.sizes s a)
    (idx : Counters s (q.sizes.length+4*q.layers.length-3) last sum) :
    let dst := q.sizes.length+4*q.layers.length+4
    ∃ t, q.test s = some (q.takeYes last sum a,t) ∧ State q.sizes t a ∧
      Delta q.sizes.length dst (dst+7+q.extraSlots) s t := by
  obtain ⟨tiny,_,_,nonempty,_,left,right,_,_,_,_,extra⟩ := bounded
  let dst := q.sizes.length+4*q.layers.length+4
  let site := 1+6*q.layers.length
  have positive := List.length_pos_iff.mpr nonempty
  obtain ⟨t,done,stored,flag,d⟩ := pairCode_ok (dst := dst) site q.gt base idx
    (by omega) (by omega) tiny left right fit.1 fit.2.1
  have test := Dynamic.flagAt_ok (site := site+7) flag
  dsimp only [site,dst] at done test
  cases shape : q.extra with
  | none =>
    refine ⟨t,?_,stored,d.widen (by omega) (by omega)⟩
    simp only [Shape.test,takeYes,shape,done,test,Except.toOption,Bind.bind,Option.bind]
    rfl
  | some e =>
    have extraFit := fit.2.2.2.2
    simp only [ExtraOK,ExtraFits,shape] at extra extraFit
    obtain ⟨v,ran,state,f⟩ := Extra.short_ok (dst := dst) site (pairValue q.left q.right q.gt last sum a)
      stored (idx.keep d (by omega) (by omega)) (by omega) (by omega) tiny
      extra.1 extra.2.1 extraFit.1 extraFit.2
    have slots : q.extraSlots = 8 := by simp [extraSlots,shape]
    refine ⟨v,?_,state,(d.widen (by omega) (by omega)).trans (f.widen (by omega) (by omega))⟩
    dsimp only [site,dst] at ran
    simp only [Shape.test,takeYes,shape,done,test,ran,Except.toOption,Bind.bind,Option.bind]

end Makoto.S1.Nest
