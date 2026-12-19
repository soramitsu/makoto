import LinkedClosureReader
import LinkedDriver

/-!
Read the actual closure's count and status tests from the same image as
the fetched batch. The observation list is required to be the sequence
of results of that program, including the first refusal and no later call.
-/
namespace NiuePay.A64.Residual.Fetch
open NiuePay.Batch Bytes Driver
open CallerInput.A64
open CallerInput.A64.ClosureCalls (ResultPair FirstFailure)
open CallerInput.A64.AdaptiveCaller (first panic)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

theorem endpoints :
    first.toNat = Mach.base + Mach.first ∧ panic.toNat = Mach.base + Mach.panic ∧
    AdapterCall.start.toNat = Mach.base + Mach.adapter ∧
    AdapterCall.batch.toNat = Mach.base + Mach.batch ∧
    Mach.adapterWords = AdapterCall.image ∧
    Mach.closureWords.take 14 = AdaptiveCaller.prefixWords ∧
    (Mach.closureWords.drop 261).take 17 = AdaptiveCaller.suffixWords ∧
    ClosureCalls.agrees Mach.closureWords first panic = true := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

def expected : Nat → Word → List ResultPair
  | 0, _ => []
  | fuel+1, lo =>
    if lo < 1000000 then
      let hi := upper .timed 65535 1000000 lo
      (hi-lo, 0) :: expected fuel hi
    else []

theorem plan :
    expected 16 0 = CallerInput.Batch.measuredRanges.map (fun (lo,hi) => (hi-lo,0)) ∧
    (ClosureCalls.decode Mach.closureWords first panic).map
        (List.map ClosureCalls.Call.range) =
      some ((List.range 16).map (fun i => (blockStart i, blockEnd i))) := by
  exact ⟨rfl,rfl⟩

def observed (p : Program) (supply : Supply) (base : Word) :
    Nat → Word → Memory → Option (List ResultPair)
  | 0, lo, _ => if lo < 1000000 then none else some []
  | fuel+1, lo, m => do
    if lo < 1000000 then
      let hi := upper .timed 65535 1000000 lo
      let part := supply lo hi
      let (out, after) ← invoke p (Chain.prepare base m part.mem) part.x part.sp
      let rc := BitVec.ofNat 8 out.code
      if rc ≠ 0 then return [(out.accepted, rc)]
      if out.accepted ≠ hi-lo then none
      else return (out.accepted, rc) :: (← observed p supply base fuel hi after)
    else return []

def Tests (e : Exit) (need seen : List ResultPair) : Prop :=
  if e.passed then seen = need else FirstFailure need seen

variable {p : Program} {supply : Supply} {base lo : Word} {m after : Memory}
    {e : Exit} {fuel : Nat}

private theorem pairs
    (ran : drive (invoke p) .timed supply base 65535 1000000 fuel lo m = some (e,after)) :
    ∃ seen, observed p supply base fuel lo m = some seen ∧ Tests e (expected fuel lo) seen := by
  induction fuel generalizing lo m with
  | zero =>
    by_cases active : lo < 1000000
    · simp only [drive, if_pos active] at ran; contradiction
    · simp only [drive, if_neg active, Option.some.injEq, Prod.mk.injEq] at ran
      rw [← ran.1]
      exact ⟨[], by rw [observed, if_neg active], rfl⟩
  | succ fuel ih =>
    by_cases active : lo < 1000000
    · rw [drive, if_pos active] at ran
      rw [observed, if_pos active, expected, if_pos active]
      let hi := upper .timed 65535 1000000 lo
      let part := supply lo hi
      cases called : invoke p (Chain.prepare base m part.mem) part.x part.sp with
      | none =>
        dsimp only [part,hi] at called
        simp only [called, Option.bind_eq_bind, Option.bind_none] at ran
        contradiction
      | some pair =>
        rcases pair with ⟨out, next⟩
        dsimp only [part,hi] at called
        simp only [called, Option.bind_eq_bind, Option.bind_some, true_and, Option.pure_def] at ran ⊢
        by_cases bad : BitVec.ofNat 8 out.code ≠ 0
        · rw [if_pos bad] at ran
          have same := (Option.some.inj ran)
          rw [if_pos bad, ← (Prod.mk.inj same).1]
          exact ⟨_, rfl, Or.inl (fun h => bad (Prod.mk.inj h).2)⟩
        · have ok := Classical.byContradiction bad
          rw [if_neg bad] at ran ⊢
          by_cases full : out.accepted ≠ upper .timed 65535 1000000 lo - lo
          · rw [if_pos full] at ran
            cases ran
          · rw [if_neg full] at ran
            obtain ⟨seen, obs, tests⟩ := ih ran
            rw [if_neg full, obs]
            refine ⟨_, rfl, ?_⟩
            unfold Tests at tests ⊢
            split at tests <;> rename_i h
            · simp only [h, if_true, tests, ok, Classical.byContradiction full]
            · rw [if_neg h, FirstFailure]
              exact Or.inr tests
    · simp only [drive, if_neg active, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at ran
      rw [← ran.1, observed, if_neg active, expected, if_neg active]
      exact ⟨[],rfl,rfl⟩

theorem terminal
    (ran : drive (invoke p) .timed supply base 65535 1000000 16 0 m = some (e,after)) :
    ∃ seen, observed p supply base 16 0 m = some seen ∧
      ClosureCalls.run Mach.closureWords first panic seen = some (if e.passed then 261 else 278) := by
  obtain ⟨seen, obs, tests⟩ := pairs ran
  have agree := endpoints.2.2.2.2.2.2.2
  refine ⟨seen, obs, ?_⟩
  unfold Tests at tests
  rw [plan.1] at tests
  split at tests <;> rename_i h
  · rw [if_pos h]
    exact (ClosureCalls.checked agree seen).mpr tests
  · rw [if_neg h]
    exact (ClosureCalls.firstFailure agree seen).mpr tests

theorem closure (p : Program) {b : Bases} {data : Data} {s : Totals}
    (initial : Stores.RecordAt m base s)
    (prepared : ∀ i, i < 16 → Prepared base 1000000 b data (blockStart i) (blockEnd i)
      (supply (blockStart i) (blockEnd i))) :
    let r := reference s data 1000000
    let inputs := window supply data
    ∃ e after seen,
      drive (invoke p) .timed inputs base 65535 1000000 16 0 m = some (e, after) ∧
      observed p inputs base 16 0 m = some seen ∧
      ClosureCalls.run Mach.closureWords first panic seen = some (if r.code = 0 then 261 else 278) ∧
      Exact step s (AdaptiveBatch.rows data 0 1000000) ⟨r.totals, e.index, e.code.toNat⟩ ∧
      Stores.RecordAt after base r.totals := by
  obtain ⟨exit, last, ran, _, ledger, exactRows, ok, _⟩ := million p initial prepared
  obtain ⟨seen, obs, pc⟩ := terminal ran
  exact ⟨exit, last, seen, ran, obs, by simpa only [ok] using pc, exactRows, ledger⟩

#print axioms endpoints
#print axioms plan
#print axioms terminal
#print axioms closure
end NiuePay.A64.Residual.Fetch
