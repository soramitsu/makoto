import CaptureCode
import CaptureInput
import CaptureValidity
import SpillImage

/-!
Run the first timing arm starting at the physical receipt array.
The starting storage has no precomputed column values. Other arms,
prefix computation, the allocator and clock code must respect the
stated memory and calling convention premises.
-/
namespace NiuePay.A64.Deferred.Capture
open NiuePay.Batch ColumnMemory ClosureFrame
open NiuePay.A64.Deferred.Image (first panic)
set_option maxRecDepth 16384
set_option maxHeartbeats 3200000

def run (m : Memory) (p s : Word) (b : Bases) (x : Regs) (slide : Word)
    (noise : Physical.Send.Noise) : Option Physical.Verdict.Exit := do
  let ops ← Code.readStores Code.body
  let pairs ← Code.readMoves Code.body
  let count ← Code.count Code.setup
  let link ← Code.resolve Code.setup Code.call Code.vtable
  let mem ← prepare ops pairs m p s b (slide+link.table) count
  let (pc, regs) ← dispatch (methodBytes (slide+link.table) (slide+link.method))
    s (slide+link.resume) x mem
  if pc = slide+first then Physical.Image.run slide regs mem noise else none

variable {s p : Word} {b : Bases} {m : Memory} {rs : List Receipt}

def Stable (m post : Memory) (s : Word) (b : Bases) :=
  ∀ q, ¬(arena s).contains q → (∀ c, c < 8 → ¬(extent b c).contains q) → post q = m q

private theorem bindStep {α β : Type} {o : Option α} {a : α} (h : o = some a)
    (f : α → Option β) : (o >>= f) = f a := by rw [h]; rfl

theorem launch (l : Layout s b) (src : Source m p rs) (size : rs.length = 1000000)
    (x : Regs) (slide : Word) (noise : Physical.Send.Noise) :
    let y := incoming x s (slide+Code.linked.resume)
    ∃ post, prepare stores moves m p s b (slide+Code.linked.table) 1000000 = some post ∧
      Physical.Verdict.Input y (headers s) b post (rs.map project) ∧
      Stable m post s b ∧ run m p s b x slide noise = Physical.Image.run slide y post noise := by
  obtain ⟨post,built,sent,ready,same⟩ := input l src size x Code.linked slide
  refine ⟨post, built, ready, same, ?_⟩
  unfold run
  rw [bindStep Code.storeSites, bindStep Code.moveSites, bindStep Code.driver.1,
      bindStep Code.driver.2, bindStep built, bindStep sent]
  exact if_pos (show slide + Code.linked.method = slide + first from rfl)

theorem outcome (l : Layout s b) (src : Source m p rs) (size : rs.length = 1000000)
    (x : Regs) (slide : Word) (noise : Physical.Send.Noise) :
    ∃ post, prepare stores moves m p s b (slide+Code.linked.table) 1000000 = some post ∧
      Physical.Verdict.Result (incoming x s (slide+Code.linked.resume)) post
        (rs.map project) first panic slide (run m p s b x slide noise)
        (Plan.timed (rs.map project)) := by
  obtain ⟨post,built,ready,_,eq⟩ := launch l src size x slide noise
  rw [eq]
  exact ⟨post, built, Physical.Image.outcome ready slide noise⟩

theorem iffValid (l : Layout s b) (src : Source m p rs) (size : rs.length = 1000000)
    (x : Regs) (slide : Word) (noise : Physical.Send.Noise) :
    (∃ ret, run m p s b x slide noise = some (.ok ret)) ↔ ∀ r ∈ rs, valid r := by
  obtain ⟨_,_,ready,_,eq⟩ := launch l src size x slide noise
  rw [eq, Physical.Image.iffValid ready]
  simp only [List.forall_mem_map, validEq]

def Rejection (rs : List Receipt) (report : DeltaStream.Report) :=
  (∀ r ∈ rs.take report.accepted, valid r) ∧
  ∃ r, rs[report.accepted]? = some r ∧ ¬valid r ∧ report.code = status r ∧
    1 ≤ report.code ∧ report.code ≤ 3 ∧
    step report.totals (project r) = (report.totals, report.code)

theorem original {report : DeltaStream.Report} (refused : Prefix.Refusal (rs.map project) report) :
    Rejection rs report := by
  refine ⟨?_, ?_⟩
  · have good := refused.valid
    rw [← List.map_take] at good
    simpa only [List.forall_mem_map, validEq] using good
  obtain ⟨row,here,bad,again⟩ := refused.next
  rw [List.getElem?_map] at here
  cases h : rs[report.accepted]? with
  | none => rw [h] at here; contradiction
  | some r =>
    rw [h, Option.map_some] at here
    cases Option.some.inj here
    have invalid : ¬valid r := fun ok => bad ((validEq r).mpr ok)
    obtain ⟨failed,lo,hi⟩ := refusal report.totals r invalid
    have same : report.code = status r := congrArg Prod.snd (again.symm.trans failed)
    exact ⟨r, rfl, invalid, same, same.symm ▸ lo, same.symm ▸ hi, again⟩

theorem firstInvalid (l : Layout s b) (src : Source m p rs) (size : rs.length = 1000000)
    (x : Regs) (slide : Word) (noise : Physical.Send.Noise) (bad : ∃ r ∈ rs, ¬valid r) :
    let rows := rs.map project
    Rejection rs (DeltaStream.observe Plan.blank 0 rows) ∧
    ∃ post, Stable m post s b ∧ Physical.Failure.Result (incoming x s (slide+Code.linked.resume))
      post rows first panic slide (run m p s b x slide noise) := by
  obtain ⟨post,_,ready,same,eq⟩ := launch l src size x slide noise
  obtain ⟨r,mem,invalid⟩ := bad
  have refused := Physical.Image.firstInvalid ready slide noise
    ⟨project r, List.mem_map_of_mem mem, fun good => invalid ((validEq r).mp good)⟩
  rw [eq]
  exact ⟨original refused.1,post,same,refused⟩

#print axioms launch
#print axioms outcome
#print axioms iffValid
#print axioms original
#print axioms firstInvalid
end NiuePay.A64.Deferred.Capture
