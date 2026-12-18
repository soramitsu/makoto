import LocalDrop

/-!
The byte-vector destructor reads only the third word of the descriptor
when deciding whether to free. Recover that word from the C sample, then
account for the actual free operands and the live allocation at that tick.
-/
namespace NativeProof.LocalCapacity
open LocalLive (Sample)
open LocalDrop (Drop Free Matches Exact vectors drops release payloads used)

abbrev Probe := Nat × Nat × Nat × Nat

def capacity (a : Sample) := (a.words.headD 0 / 2^128) % 2^64
def enabled (a : Sample) := capacity a != 0
def sample (a : Sample) : Probe := (41, a.tick, capacity a, if enabled a then 1 else 0)
def trace (ls : List (List Sample)) := ls.map fun xs => (vectors xs).map sample

variable {d : Drop} {a : Sample} {r : LocalPlan.Row} {xs : List Sample} {rs : List Free}
  {ls : List (List Sample)} {fs : List (List Free)}

-- The general C test is not a check for an all-zero representation.
-- Equality with the old filter follows from the checked fixture layout.
theorem operand (m : Matches d a) :
    capacity a = (release a).size ∧ (capacity a = 0 ↔ d.owner = 0) ∧
      enabled a = (a.words != [0]) := by
  have value := m.2.2.2
  by_cases h : d.owner = 0
  · rw [if_pos h] at value
    simp [enabled, capacity, release, value, h]
  · rw [if_neg h] at value
    obtain ⟨ptr, size, bound, _⟩ := value
    have bits : a.words ≠ [0] := by
      intro zero
      simp [release, zero] at ptr
    have cap : capacity a = (release a).size :=
      Nat.mod_eq_of_lt (show (release a).size < 2^64 by omega)
    refine ⟨cap, by simp [cap, Nat.ne_of_gt size, h], ?_⟩
    apply Bool.eq_iff_iff.mpr
    simp [enabled, bne_iff_ne, cap, Nat.ne_of_gt size, bits]

private theorem field (ok : Exact r xs rs) (mem : a ∈ vectors xs) :
    enabled a = (a.words != [0]) := by
  obtain ⟨k, lt, eq⟩ := List.mem_iff_getElem.mp mem
  have inside : k < ((drops r).zip (vectors xs)).length := by
    rw [List.length_zip, ok.2.1, Nat.min_self]
    exact lt
  have entry := ok.2.2.1 _ (List.getElem_mem inside)
  rw [List.getElem_zip, eq] at entry
  exact (operand entry).2.2

theorem ordered (ok : Exact r xs rs) :
    payloads rs = ((vectors xs).filter enabled).map release := by
  have eq : (vectors xs).filter enabled = used xs :=
    List.filter_congr fun _ mem => field ok mem
  rw [eq, ok.2.2.2.1]

abbrev Totals (ls : List (List Sample)) :=
  (ls.flatMap vectors).length = 66 ∧
  ((ls.flatMap vectors).filter fun a => !enabled a).length = 23 ∧
  ((ls.flatMap vectors).filter enabled).length = 43

theorem totals (ok : LocalDrop.Verified ls fs) : Totals ls := by
  have seen : ∀ a ∈ ls.flatMap vectors, enabled a = (a.words != [0]) := by
    intro a mem
    obtain ⟨ys, inRows, member⟩ := List.mem_flatMap.mp mem
    obtain ⟨i, good, rfl⟩ := List.mem_iff_getElem.mp inRows
    have inside : i < LocalPlan.plan.length := by
      rw [LocalPlan.totals.1, ← ok.totals.1]
      exact good
    obtain ⟨_, _, shared, _, checked, _⟩ := ok.each i _ (List.getElem?_eq_getElem inside)
    rw [List.getElem?_eq_getElem good] at shared
    cases shared
    exact field checked member
  have skip : (ls.flatMap vectors).filter (fun a => !enabled a) =
      (ls.flatMap vectors).filter (fun a => a.words == [0]) :=
    List.filter_congr fun a mem => by
      rw [seen a mem]
      exact Bool.not_not _
  obtain ⟨all, empty, taken, _⟩ := ok.totals.2.2
  refine ⟨all, by rw [skip, empty], ?_⟩
  rw [List.filter_congr seen, List.filter_flatMap]
  exact taken

-- A capacity of zero skips the call. A positive capacity consumes the
-- exact live block specified by this operand, even at a repeated tick.
def Bound (calls : ArenaTrace.Groups) (stop : List Arena.Event) (ls : List (List Sample))
    (fs : List (List Free)) : Prop :=
  ∀ (i k : Nat) (r : LocalPlan.Row) (d : Drop), LocalPlan.plan[i]? = some r →
    (drops r)[k]? = some d →
    ∃ xs rs a, ls[i]? = some xs ∧ fs[i]? = some rs ∧ (vectors xs)[k]? = some a ∧
      ((trace ls)[i]?.bind fun row => row[k]?) = some (sample a) ∧
      (capacity a = 0 → release a ∉ rs) ∧
      (capacity a ≠ 0 → release a ∈ rs ∧
        ∃ es b, (calls ++ [stop])[i]? = some es ∧ es[a.tick]? = some (Arena.Event.free b) ∧
          b.serial = d.owner ∧ b.size = capacity a ∧ ReleaseSite.observe a.tick b = release a ∧
          ReleaseSite.Live (((calls ++ [stop]).take i).flatten ++ es.take a.tick) b)

theorem bind {calls : ArenaTrace.Groups} {stop : List Arena.Event}
    (live : LocalDrop.Bound calls stop ls fs) : Bound calls stop ls fs := by
  intro i k row item active reached
  obtain ⟨xs,rs,a,hxs,hrs,ha,_,m,skip,take⟩ := live i k row item active reached
  obtain ⟨size, empty, _⟩ := operand m
  refine ⟨xs,rs,a,hxs,hrs,ha,?_,fun zero => (skip (empty.mp zero)).2,?_⟩
  · simp only [trace, List.getElem?_map, hxs, Option.map_some, Option.bind_some, ha]
  · intro pos
    obtain ⟨sent,es,b,group,tick,id,_,eq,valid⟩ := take (mt empty.mpr pos)
    exact ⟨sent,es,b,group,tick,id,by rw [size, ← eq]; rfl,eq,valid⟩

-- A sentinel pointer with zero capacity must not trigger a free.
-- A reserved but empty vector must still release its storage.
theorem controls :
    let z : Sample := ⟨41,3,9,8,[8]⟩
    sample z = (41,3,0,0) ∧
    sample {z with words := [8 + 2^128 * 4]} = (41,3,4,1) ∧
    sample {z with words := [8 + 2^64 * 2 + 2^128 * 4]} = (41,3,4,1) := by
  decide +kernel

run_cmd do
  checkNativeProofAxioms ``operand
  checkNativeProofAxioms ``ordered
  checkNativeProofAxioms ``totals
  checkNativeProofAxioms ``bind
  checkNativeProofAxioms ``controls

end NativeProof.LocalCapacity
