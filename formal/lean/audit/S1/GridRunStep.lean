import GridRunRanges

/-! The selected call consumes one oracle draw even if the allocation
is refused. Success uses the existing mixed-frame proof for the helper,
including the move into formal 3 and its consumption before return. -/
namespace Makoto.S1.Grid
open Forest (Roots State Delta)

variable {s : Frame} {ns : List Nat} {a : Roots} {g : Call} {dst n k r : Nat} {x : Int}

theorem Call.step_ok (site : Nat) (oracle : Heap.Oracle) (cursor : Nat)
    (base : State ns s a) (idx : Counters s r n k)
    (arg : s (ns.length+1) = some (.num .u8 x)) (small : Ty.u8.Fits x)
    (far : ns.length ≤ r) (early : r+6 < dst) (tiny : ∀ z ∈ ns, z ≤ 65535)
    (ord : g.Bounded ns.length) (fit : g.Fits ns n k)
    (free : s dst = none ∧ s (dst+1) = none) :
    ∃ t, g.step oracle ns.length dst site s cursor r = some (t,cursor+1) ∧
      State ns t (if oracle cursor then (g.atPoint n k).changed 0 x a else a) ∧
      Delta ns.length (dst+2) (dst+14) s t := by
  have alloc := Forest.allocate arg free oracle cursor
  cases grant : oracle cursor
  · exact ⟨s,by simp [step,alloc,grant],base,Delta.refl⟩
  let v := setSlot s (dst+1) (some (.box (.num .u8 x)))
  have store : State ns v a := base.slot _ (by omega)
  have fixed (j : Nat) (h : j ≠ dst+1) : v j = s j := slot_frame _ _ h
  have current : Counters v r n k :=
    ⟨(fixed _ (by omega)).trans idx.outer,(fixed _ (by omega)).trans idx.inner⟩
  obtain ⟨u,run,stored,checked,stable⟩ := ranges_ok site store current far early tiny ord fit
  have pack : u (dst+1) = some (.box (.num .u8 x)) :=
    (stable.off _ (by omega) (by omega)).trans (if_pos rfl)
  obtain ⟨bounds,actual⟩ := specialize tiny ord fit
  obtain ⟨t,_,_,call,_,_,_,_,_,_,state,keep,gone⟩ :=
    Forest.invoke_ok stored checked pack (by omega) bounds actual small
  change Chain.invoke (g.plan dst) u = some t at call
  refine ⟨t,?_,state,?_,?_⟩
  · unfold v at run
    simp [step,alloc,grant,run,call]
  · intro j high off
    by_cases owned : j = dst+1
    · subst j
      exact gone.trans free.2.symm
    exact (keep j high owned).trans ((stable.off j high off).trans (fixed j owned))
  · intro j high
    by_cases owned : j = dst+1
    · subst j
      exact .inl (gone.trans free.2.symm)
    rw [keep j high owned,← fixed j owned]
    exact stable.scalar j high

end Makoto.S1.Grid
