import ForestRunSchedule

/-! Follow the selected arm and then the common continuation. Proofs of
bounds are required only on the reached path. The unselected arm cannot
advance the oracle or modify any slot. -/
namespace Makoto.S1.Forest

variable {s : Frame} {ns : List Nat} {a : Roots} {c : Code}
  {dst src k : Nat} {x : Int}

theorem read_flag (site dst : Nat) (s : Frame) (b : Bool) :
    Dynamic.flagAt site (setSlot s dst (some (.scalar (.flag b)))) dst = .ok b :=
  Dynamic.flagAt_ok (if_pos rfl)

set_option maxHeartbeats 1600000 in
theorem Code.run_ok (site : Nat) (oracle : Heap.Oracle) (cursor : Nat)
    (base : State ns s a) (idx : s src = some (.num .usize k))
    (arg : s (ns.length+1) = some (.num .u8 x)) (small : Ty.u8.Fits x)
    (early : src < dst) (far : ns.length ≤ src) (after : ns.length+1 < dst)
    (tiny : ∀ n ∈ ns, n ≤ 65535) (ord : c.Bounded ns.length) (fit : c.Fits ns k)
    (free : Vacant s dst c) :
    ∃ t, c.run oracle ns.length src dst site s cursor =
        some (t,cursor+(c.attempts k).length) ∧
      State ns t (effect oracle x (c.attempts k) cursor a) ∧ Vacant t dst c ∧
      Delta ns.length dst (dst+c.slots) s t := by
  induction c generalizing site cursor s a dst with
  | done => exact ⟨s,rfl,base,free,Delta.refl⟩
  | call g more ih =>
    rw [Bounded] at ord
    rw [Fits] at fit
    rw [Vacant] at free
    obtain ⟨u,one,store,d⟩ :=
      g.step_ok site oracle cursor base idx arg small early far tiny ord.1 fit.1 free.1
    have start := free.2.keep (t := u) fun j lo _ => d.off j (by omega) (by omega)
    obtain ⟨t,tail,final,clear,frame⟩ := ih (site+12) (cursor+1) store
      ((d.off _ far (by omega)).trans idx) ((d.off _ (by omega) (by omega)).trans arg)
      (by omega) (by omega) ord.2 fit.2 start
    rw [attempts,slots]
    have all : Delta ns.length (dst+2) (dst+(14+more.slots)) s t :=
      (d.widen (by omega) (by omega)).trans (frame.widen (by omega) (by omega))
    refine ⟨t,?_,final,⟨⟨(all.off _ (by omega) (by omega)).trans free.1.1,
      (all.off _ (by omega) (by omega)).trans free.1.2⟩,clear⟩,all.widen (by omega) (by omega)⟩
    simp [run,one,tail]
    omega
  | branch limit y z more hy hz hm =>
    rw [Bounded] at ord
    rw [Fits] at fit
    rw [Vacant] at free
    let t := setSlot s dst (some (.scalar (.flag (decide (k < limit)))))
    have step : Delta ns.length dst (dst+1) s t := Delta.slot _ _ (by omega) (by omega)
    have state : State ns t a := base.slot _ (by omega)
    have idx' := (step.off _ far (by omega)).trans idx
    have arg' := (step.off _ (by omega) (by omega)).trans arg
    let left := y.run oracle ns.length src (dst+1) (site+2)
    let right := z.run oracle ns.length src (dst+1+y.slots) (site+2+y.sites)
    let trace := if k < limit then y.attempts k else z.attempts k
    have arms : ∃ u,
        (if k < limit then left t cursor else right t cursor) = some (u,cursor+trace.length) ∧
        State ns u (effect oracle x trace cursor a) ∧ Vacant u (dst+1) y ∧
        Vacant u (dst+1+y.slots) z ∧ Delta ns.length dst (dst+1+y.slots+z.slots) s u := by
      by_cases take : k < limit
      · obtain ⟨u,result,store,vacant,keep⟩ := hy (site+2) cursor state idx' arg'
          (by omega) (by omega) ord.2.1 (by simpa only [if_pos take] using fit.1)
          (free.1.slot _ (by omega))
        have d : Delta ns.length dst (dst+1+y.slots) s u :=
          (step.widen (by omega) (by omega)).trans (keep.widen (by omega) (by omega))
        simp only [trace,if_pos take]
        exact ⟨u,result,store,vacant,free.2.1.keep (fun j lo _ => d.off j (by omega) (by omega)),
          d.widen (by omega) (by omega)⟩
      · obtain ⟨u,result,store,vacant,keep⟩ := hz (site+2+y.sites) cursor state idx' arg'
          (by omega) (by omega) ord.2.2.1 (by simpa only [if_neg take] using fit.1)
          (free.2.1.slot _ (by omega))
        simp only [trace,if_neg take]
        refine ⟨u,result,store,free.1.keep ?_,vacant,
          (step.widen (by omega) (by omega)).trans (keep.widen (by omega) (by omega))⟩
        intro j lo hi
        exact (keep.off j (by omega) (by omega)).trans (step.off j (by omega) (by omega))
    obtain ⟨u,result,store,clearY,clearZ,d⟩ := arms
    have start := free.2.2.keep (t := u) fun j lo _ => d.off j (by omega) (by omega)
    obtain ⟨v,tail,final,clear,frame⟩ := hm (site+2+y.sites+z.sites) (cursor+trace.length) store
      ((d.off _ far (by omega)).trans idx) ((d.off _ (by omega) (by omega)).trans arg)
      (by omega) (by omega) ord.2.2.2 fit.2 start
    rw [attempts,slots,effect_append]
    refine ⟨v,?_,final,⟨clearY.keep (fun j lo hi => frame.off j (by omega) (by omega)),
      clearZ.keep (fun j lo hi => frame.off j (by omega) (by omega)),clear⟩,
      (d.widen (by omega) (by omega)).trans (frame.widen (by omega) (by omega))⟩
    simp only [run,Forest.branch,Dynamic.cmp_lt ⟨6,site⟩ idx ord.1,read_flag,
      Except.toOption,Bind.bind,Option.bind,decide_eq_true_eq,List.length_append,← Nat.add_assoc]
    unfold left right t at result
    by_cases take : k < limit
    · rw [if_pos take] at result ⊢
      rw [result]
      exact tail
    · rw [if_neg take] at result ⊢
      rw [result]
      exact tail

end Makoto.S1.Forest
