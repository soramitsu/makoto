import CaptureInitialized
import CaptureDefects

/-!
One edit at any position. The global count and seven sums at refusal
refer to the prefix of the unmodified input. The assertion transfer,
its arguments, the tuple in memory and the bytes of the altered input
are observations of the same execution.
-/
namespace NiuePay.A64.Deferred.Capture.Initialized.Fault
open NiuePay.Batch ColumnMemory ClosureFrame
open NiuePay.A64.Deferred.Image (first panic)
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
attribute [local irreducible] Retail.generate run

variable {rs : List Receipt} {i : Nat} {r : Receipt}

theorem exactIndex (good : ∀ a ∈ rs, valid a) (idx : i < rs.length)
    {report : DeltaStream.Report} (stop : Rejection (rs.set i r) report) :
    report.accepted = i ∧ report.code = status r := by
  obtain ⟨_, a, atStop, wrong, code, _⟩ := stop
  have here : (rs.set i r)[i]? = some r := List.getElem?_set_self idx
  have same : report.accepted = i := by
    by_cases ne : i = report.accepted
    · exact ne.symm
    rw [List.getElem?_set_ne ne] at atStop
    exact (wrong (good _ (List.mem_of_getElem? atStop))).elim
  rw [same, here] at atStop
  exact ⟨same, code.trans (congrArg status (Option.some.inj atStop).symm)⟩

def Stopped (c : Context) (rs : List Receipt) (i : Nat) (r : Receipt) (code : Nat) :=
  let edited := rs.set i r
  let x := incoming c.x c.space.s (c.slide+Code.linked.resume)
  let rows := edited.map project
  ∃ report last,
    execute c edited = some (.assertion (c.slide+panic) (c.slide+ClosureCalls.address first 281)
      (offset (sp x) 96) (offset (sp x) 112) last) ∧
    Physical.Trace.Evidence x 0 (Plan.slices rows Plan.ranges) last report ∧
    report.accepted = i ∧ report.code = code ∧
    Sums Plan.blank report.totals (fun w => (((rs.take i).map project).map w).sum) ∧
    step report.totals (project r) = (report.totals, code) ∧
    ∀ q, (receipts c.space.p).contains q → last q = initial c edited q

theorem replacement (c : Context) (size : rs.length = 1000000)
    (good : ∀ a ∈ rs, valid a) (idx : i < rs.length) (bad : ¬valid r) :
    Stopped c rs i r (status r) := by
  have len : (rs.set i r).length = 1000000 := List.length_set.trans size
  have here : (rs.set i r)[i]? = some r := List.getElem?_set_self idx
  obtain ⟨stop, _, _, failure⟩ := firstInvalid c.space.layout (placed c len) len
    c.x c.slide c.noise ⟨r, List.mem_of_getElem? here, bad⟩
  obtain ⟨same, code⟩ := exactIndex good idx stop
  obtain ⟨refused, last, exit, trace, _⟩ := failure
  have sums := refused.sums
  rw [same, ← List.map_take, List.take_set, List.set_eq_of_length_le
    (by rw [List.length_take]; omega : (rs.take i).length ≤ i)] at sums
  obtain ⟨e, ran, safe⟩ := preserved c len
  unfold execute at ran
  rw [exit] at ran
  cases Option.some.inj ran
  exact ⟨_, last, exit, trace, same, code, sums, (refusal _ _ bad).1, safe⟩

theorem seeded (c : Context) (state d : Word) (i : Fin 1000000) :
    let original := Retail.generate 1000000 state
    let r := original[i.val]'(by rw [Retail.count]; exact i.isLt)
    Stopped c original i.val (Defects.corrupt r d) (Defects.expected r d) := by
  have idx : i.val < (Retail.generate 1000000 state).length := by
    rw [Retail.count]
    exact i.isLt
  have mem := List.mem_of_getElem (rfl : (Retail.generate 1000000 state)[i.val] = _)
  have good := Retail.allValid _ state _ mem
  obtain ⟨account, revision⟩ := Retail.allFixed _ state _ mem
  dsimp only
  rw [← Defects.outcome _ d good]
  exact replacement c (Retail.count _ state) (Retail.allValid _ state) idx
    (Defects.invalid _ d good account revision)

#print axioms exactIndex
#print axioms replacement
#print axioms seeded
end NiuePay.A64.Deferred.Capture.Initialized.Fault
