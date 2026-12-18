import LocalCaller

/-!
Bind the caller's memcmp arguments to the generated search frame
from the same process. Match every probe before filtering out length
mismatches and empty keys. Reversing the two operands preserves the
equality result, so keep both ordered addresses.
-/
namespace NativeProof.LocalOperands
open PlainTrace (Cell Frame Sample)
open LocalCaller (Observation plan)
open LocalLookup (Candidate)

abbrev Comparison := Nat × Nat × Nat × Nat
abbrev Calls := List (List Comparison)

structure Probe where
  base : Nat
  len : Nat
  cap : Nat
  entry : Nat
  key : Cell

def probe : Sample → Option Probe
  | .probe p n c i key => some ⟨p,n,c,i,key⟩
  | .read .. => none

def probes (f : Frame) := f.data.filterMap probe

abbrev Pair := Candidate × Probe
def aligned (o : Observation) (f : Frame) := o.probes.zip (probes f)

abbrev Separate (p q width : Nat) :=
  0 < p ∧ 0 < q ∧ p + width ≤ 2^64 ∧ q + width ≤ 2^64 ∧
    (p + width ≤ q ∨ q + width ≤ p)

abbrev Compared (f : Frame) (p : Probe) := 0 < p.key.len ∧ p.key.len = f.query.len

abbrev Aligned (f : Frame) (a : Candidate) (p : Probe) :=
  p.base = f.selected.ptr ∧ p.len = f.selected.len ∧ p.cap = f.selected.cap ∧
  p.entry = a.1 ∧ p.entry < p.len ∧ p.key.addr = p.base + 48*p.entry ∧
  p.key.len = a.2.1.length ∧ p.key.len ≤ p.key.cap ∧
  (if Compared f p then
    (a.2.2 = 1 ∨ a.2.2 = 2) ∧ Separate p.key.ptr f.query.ptr p.key.len
   else a.2.2 = 0)

def emit (f : Frame) (pair : Pair) : Option Comparison :=
  let p := pair.2
  if Compared f p then some (p.key.ptr, f.query.ptr, p.key.len, pair.1.2.2) else none

abbrev Matches (o : Observation) (f : Frame) (row : List Comparison) :=
  f.query.len = o.steps.length ∧ f.query.len ≤ f.query.cap ∧
  f.selected.len = o.len ∧ f.selected.cap = o.cap ∧
  (probes f).length = o.probes.length ∧
  (∀ pair ∈ aligned o f, Aligned f pair.1 pair.2) ∧
  row = (aligned o f).filterMap (emit f)

-- The length checks prevent a zip from hiding unpaired probes,
-- whole rows or calls following an early return.
def check (frames : List Frame) (cs : Calls) : Bool :=
  decide (frames.length = plan.length ∧ cs.length = plan.length ∧
    ∀ z ∈ plan.zip (frames.zip cs), Matches z.1 z.2.1 z.2.2)

def Bound (o : Observation) (f : Frame) (c : Comparison) : Prop :=
  ∃ a p, (a,p) ∈ aligned o f ∧
    Sample.probe p.base p.len p.cap p.entry p.key ∈ f.data ∧
    Aligned f a p ∧ Compared f p ∧
    c = (p.key.ptr, f.query.ptr, p.key.len, a.2.2) ∧
    (a.2.2 = 1 ∨ a.2.2 = 2) ∧ Separate p.key.ptr f.query.ptr p.key.len

variable {o : Observation} {f : Frame} {row : List Comparison} {c : Comparison}
  {frames : List Frame} {cs : Calls} {n : Nat}

theorem operand (valid : Matches o f row) (seen : c ∈ row) : Bound o f c := by
  obtain ⟨_,_,_,_,_,pairs,source⟩ := valid
  rw [source] at seen
  obtain ⟨⟨a,p⟩, mem, used⟩ := List.mem_filterMap.mp seen
  have reached : p ∈ probes f := List.of_mem_zip mem |>.2
  have recorded : Sample.probe p.base p.len p.cap p.entry p.key ∈ f.data := by
    obtain ⟨s, inside, hit⟩ := List.mem_filterMap.mp reached
    cases s with
    | read => contradiction
    | probe =>
      cases hit
      exact inside
  have pair : Aligned f a p := pairs (a,p) mem
  by_cases eq : Compared f p
  · simp only [emit, if_pos eq, Option.some.injEq] at used
    have last := pair.2.2.2.2.2.2.2.2
    rw [if_pos eq] at last
    exact ⟨a,p,mem,recorded,pair,eq,used.symm,last⟩
  · simp [emit, eq] at used

def Verified (frames : List Frame) (cs : Calls) : Prop :=
  frames.length = 35 ∧ cs.length = 35 ∧
  ∀ n : Nat, n < 35 → ∃ o f row,
    plan[n]? = some o ∧ frames[n]? = some f ∧ cs[n]? = some row ∧
    Matches o f row ∧ ∀ c ∈ row, Bound o f c

theorem verify (ok : check frames cs = true) : Verified frames cs := by
  have total : plan.length = 35 := by decide +kernel
  simp only [check, decide_eq_true_eq] at ok
  obtain ⟨nf,nc,all⟩ := ok
  refine ⟨nf.trans total,nc.trans total,?_⟩
  intro i lt
  have hp : i < plan.length := by rwa [total]
  have hf : i < frames.length := by rwa [nf]
  have hc : i < cs.length := by rwa [nc]
  have atPlan := List.getElem?_eq_getElem hp
  have atFrame := List.getElem?_eq_getElem hf
  have atCall := List.getElem?_eq_getElem hc
  have pair : (plan.zip (frames.zip cs))[i]? = some (plan[i],frames[i],cs[i]) :=
    List.getElem?_zip_eq_some.mpr ⟨atPlan,List.getElem?_zip_eq_some.mpr ⟨atFrame,atCall⟩⟩
  have row := all _ (List.mem_of_getElem? pair)
  exact ⟨_,_,_,atPlan,atFrame,atCall,row,fun _ mem => operand row mem⟩

def swap (c : Comparison) : Comparison := (c.2.1,c.1,c.2.2)

theorem distinct (bound : Bound o f c) : c.2.1 = f.query.ptr ∧ c.1 ≠ f.query.ptr := by
  obtain ⟨_,p,_,_,_,⟨positive,_⟩,rfl,_,_,_,_,_,apart⟩ := bound
  exact ⟨rfl, show p.key.ptr ≠ f.query.ptr by omega⟩

-- The argument order cannot be excused by a second comparison in
-- the same search, even if both calls compared equal contents.
theorem swapped {other : Calls} {changed : List Comparison}
    (ok : check frames cs = true) (atRow : cs[n]? = some row) (seen : c ∈ row)
    (atChange : other[n]? = some changed) (reversed : swap c ∈ changed) :
    check frames other = false := by
  have good := verify ok
  have lt : n < 35 := good.2.1 ▸ (List.getElem?_eq_some_iff.mp atRow).choose
  obtain ⟨_,f,_,_,frame,here,_,all⟩ := good.2.2 n lt
  cases Option.some.inj (atRow.symm.trans here)
  have diff := (distinct (all c seen)).2
  cases accepted : check frames other with
  | false => rfl
  | true =>
    obtain ⟨_,_,_,_,frame',here',_,otherAll⟩ := (verify accepted).2.2 n lt
    cases Option.some.inj (frame.symm.trans frame')
    cases Option.some.inj (atChange.symm.trans here')
    exact (diff (distinct (otherAll _ reversed)).1).elim

run_cmd do
  checkNativeProofAxioms ``operand
  checkNativeProofAxioms ``verify
  checkNativeProofAxioms ``distinct
  checkNativeProofAxioms ``swapped

end NativeProof.LocalOperands
