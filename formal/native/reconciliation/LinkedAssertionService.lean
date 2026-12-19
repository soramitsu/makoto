import LinkedAssertionBytes

/-! The handler arguments belong to the actual first refused call of
the measured program. This extends the service proof up to the handler's
entry. The Rust panic runtime itself remains outside this semantics. -/
namespace NiuePay.A64.Residual.Assertion
open NiuePay.Batch Bytes Driver Transfer
open CallerInput.A64.ClosureCalls (ResultPair)
open CallerInput.A64.AdaptiveCaller (first panic)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

theorem stopped {p : Fetch.Program} {base lo hi used : Word} {rc : Byte}
    {m last : Memory} {inputs : Supply}
    (ran : drive (Fetch.invoke p) .timed inputs base 65535 1000000 16 0 m =
        some (.refusal lo hi used rc,last)) :
    ∃ good : List ResultPair, good.length < 16 ∧ lo = blockStart good.length ∧
      hi = blockEnd good.length ∧ rc ≠ 0 ∧ (∀ v ∈ good, v.2 = 0) ∧
      Fetch.observed p inputs base 16 0 m = some (good ++ [(used, rc)]) := by
  suffices ∀ (fuel i : Nat) (mem : Memory), i < 16 →
      drive (Fetch.invoke p) .timed inputs base 65535 1000000 fuel (blockStart i) mem =
        some (.refusal lo hi used rc,last) →
      ∃ good : List ResultPair, i+good.length < 16 ∧ lo = blockStart (i+good.length) ∧
        hi = blockEnd (i+good.length) ∧ rc ≠ 0 ∧ (∀ v ∈ good, v.2 = 0) ∧
        Fetch.observed p inputs base fuel (blockStart i) mem = some (good ++ [(used, rc)]) by
    simpa only [Nat.zero_add] using this 16 0 m (by decide) ran
  intro fuel
  induction fuel with
  | zero =>
    intro i mem index h
    rw [drive] at h
    split at h <;> cases h
  | succ fuel ih =>
    intro i mem index h
    obtain ⟨pos,_,_,_,more,done⟩ := schedule i index
    have active : blockStart i < 1000000 := by
      rw [BitVec.lt_def, pos]
      change _ < 1000000
      omega
    rw [drive, if_pos active] at h
    rw [Fetch.observed, if_pos active]
    let v := inputs (blockStart i) (blockEnd i)
    cases call : Fetch.invoke p (Chain.prepare base mem v.mem) v.x v.sp with
    | none =>
      unfold v blockEnd at call
      simp only [call, Option.bind_eq_bind, Option.bind_none] at h
      cases h
    | some pair =>
      obtain ⟨out,after⟩ := pair
      unfold v blockEnd at call
      simp only [call, Option.bind_eq_bind, Option.bind_some, Option.pure_def, true_and] at h ⊢
      by_cases failed : BitVec.ofNat 8 out.code ≠ 0
      · rw [if_pos failed] at h
        cases h
        exact ⟨[],index,rfl,rfl,failed,by simp,by rw [if_pos failed]; rfl⟩
      rw [if_neg failed] at h
      rw [if_neg failed]
      split at h
      next => cases h
      next complete =>
        rw [if_neg complete]
        by_cases later : i < 15
        · have eq := (more later).1
          unfold blockEnd at eq
          rw [eq] at h
          obtain ⟨tail,small,fromAt,toAt,bad,clean,obs⟩ := ih (i+1) after (by omega) h
          rw [eq, obs]
          refine ⟨(_,_)::tail,?_,?_,?_,bad,?_,rfl⟩
          · rw [List.length_cons]; omega
          · rw [List.length_cons, show i + (tail.length+1) = i+1+tail.length by omega, fromAt]
          · rw [List.length_cons, show i + (tail.length+1) = i+1+tail.length by omega, toAt]
          · intro v hv
            rcases List.mem_cons.mp hv with rfl | rest
            · exact Classical.byContradiction failed
            exact clean v rest
        · have finish := (done (by omega)).2.1
          unfold blockEnd at finish
          rw [finish] at h
          cases fuel <;> rw [drive, if_neg (by decide)] at h <;> cases h

variable {x : Regs} {m : Memory} {h : Word} {b : Bases} {data : Data}

/-- Decode the actual assertion transfer from the contents of the two
return registers. The global rejection index is the local count plus
the beginning of the last reached span. Both handler arguments point
into the remaining 32 bytes between the ledger and the saved registers. -/
theorem refusal (p : Fetch.Program) (ready : Ready x m h b data) (slide : Word)
    (bad : (reference blank data 1000000).code ≠ 0) :
    let r := reference blank data 1000000
    let base := Transfer.start x
    ∃ (good : List ResultPair) (actual : ResultPair) (last after : Memory),
      let seen := good ++ [actual]
      let i := good.length
      let point := entry base slide
      begin x m = some ⟨started x h, init x m h⟩ ∧
      (∀ scratch, Adapter.series p (started x h) slide scratch 16 0 (init x m h) =
        some (seen,last)) ∧
      CallerInput.A64.ClosureCalls.run Mach.closureWords first panic seen = some 278 ∧
      i < 16 ∧ (∀ v ∈ good, v.2 = 0) ∧
      actual.1.toNat < (width i).toNat ∧ actual.2.toNat = r.code ∧
      (blockStart i).toNat + actual.1.toNat = r.accepted ∧
      Exact step blank (AdaptiveBatch.rows data 0 1000000)
        ⟨r.totals,blockStart i + actual.1,actual.2.toNat⟩ ∧
      dispatch Mach.closureWords i (started x h 29) slide last actual = some (point,after) ∧
      read after point.x0 = some actual ∧ read after point.x1 = some (width i, 0) ∧
      point.pc = slide + panic ∧ point.lr = slide + CallerInput.A64.ClosureCalls.address first 281 ∧
      Stores.RecordAt after base r.totals ∧
      (∀ q, outside base q → after q = last q) ∧
      (∀ q : Word, (x 8).toNat ≤ q.toNat → q.toNat < (x 8).toNat + 96 → after q = last q) := by
  intro r base
  obtain ⟨entryState,e,last,seen,pc,initEq,_,_,ran,obs,live,checks,exactRows,record,terminal⟩ :=
    endToEnd p ready slide
  rw [Transfer.measured ready.toInput] at initEq
  cases initEq
  rw [if_neg bad] at terminal
  subst pc
  have prep : ∀ i, i < 16 → Prepared base 1000000 b data (blockStart i) (blockEnd i)
      (calls x m h b data slide (blockStart i) (blockEnd i)) :=
    Adapter.preparedAt (layout ready) slide
  obtain ⟨e',last',ran',matched,_⟩ :=
    Fetch.million p (initialized ready.toInput).1 prep
  have eq := Option.some.inj (ran.symm.trans ran')
  cases eq
  obtain ⟨accepted,code,valid⟩ := matched
  cases e with
  | done i => exact False.elim (bad code.symm)
  | refusal lo hi used rc =>
    obtain ⟨good,index,low,high,nonzero,clean,ended⟩ := stopped ran
    have agree := Option.some.inj (obs.symm.trans ended)
    subst seen
    subst lo
    subst hi
    obtain ⟨_,_,offset,small,_,_⟩ := valid
    have short : used.toNat < (width good.length).toNat := by
      unfold width
      rw [BitVec.toNat_sub]
      omega
    have different : (used,rc) ≠ (width good.length, 0) := fun eq => nonzero (Prod.mk.inj eq).2
    have fit := (span ready.toInput).1
    have room : base.toNat + 176 ≤ 2^64 := by unfold base; omega
    have memory := arguments (m := last) (actual := (used,rc))
      (expected := (width good.length,0)) room
    refine ⟨good, (used,rc), last, snapshot base last (used,rc) (width good.length, 0),
      Transfer.measured ready.toInput, live, checks, index, clean, short, code,
      offset.symm.trans accepted, exactRows, ?_, memory.1, memory.2, rfl, rfl,
      ledger room record, unchanged room, ?_⟩
    · change dispatch Mach.closureWords good.length (base+160) slide last (used,rc) = _
      rw [reaches _ index, if_neg different]
    · intro q lo hi
      apply unchanged room
      have sep := ready.resultApart
      have bottom := (span ready.toInput).2.2
      unfold Stores.Separate at sep
      unfold outside base
      omega

#print axioms stopped
#print axioms refusal
end NiuePay.A64.Residual.Assertion
