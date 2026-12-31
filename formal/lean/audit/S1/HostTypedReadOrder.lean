import HostTypedIndexCases
import HostTypedReadEval

/-! Checking the next clause does not require that clause to hold.
    Use only facts without direct sequence reads from earlier clauses.
    In particular the input result needs no precondition. -/
namespace Makoto.S1.Raw.Full.Goal.WindowsMeaning.Specifications.Bounds
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6300000
set_option maxRecDepth 8192

variable {p : Schema.Program} {r : Table} {m : Meaning} {v : View}
    {x y : Image} {a b e : Spec} {w : IntTy} {t : Schema.Ty} {sp : Span}

variable {f : Func} {cs : List Clause} {q : Quantities} {post : Bool}

def Passed (p : Schema.Program) (m : Meaning) (v : View) (cs : List Clause) : Prop :=
  ∀ c ∈ cs, clear c.prop = true → Refinements.ordinary c.prop = true → (@mean m p v c.prop).yes

def Ordered (p : Schema.Program) (m : Meaning) (v : View) (cs : List Clause) : Prop :=
  ∀ prior c tail, cs = prior ++ c :: tail → Passed p m v prior →
    ReadsAs p m v c.prop (@mean m p v c.prop)

def First (p : Schema.Program) (m : Meaning) (v : View) (cs : List Clause) : Prop :=
  ∀ c tail, cs = c :: tail → clear c.prop = true → Refinements.ordinary c.prop = true →
    (@mean m p v c.prop).yes

theorem known (defs : accepts p r = true) (ok : Context p f post emptyNames q v)
    (first : First p (interpretation p r) v cs) :
    Valid q (leading p r f post cs) := by
  cases cs with
  | nil => exact vacuous
  | cons c rest =>
    rw [leading]
    split <;> try exact vacuous
    rename_i plain
    obtain ⟨clean,plain⟩ := Bool.and_eq_true_iff.mp plain
    exact inferred defs ok (first c rest rfl clean plain)

theorem ordered (base : ∀ c ∈ cs, First p m v cs → Safe p m v c.prop) : Ordered p m v cs := by
  intro prior c tail eq passed
  by_cases plain : clear c.prop = true
  · exact .atom plain
  apply evaluated
  apply base c (by rw [eq]; exact List.mem_append_right _ List.mem_cons_self)
  intro d rest first clean regular
  cases prior with
  | nil =>
    have same : c = d := (List.cons.inj (show c :: tail = d :: rest from eq.symm.trans first)).1
    exact (plain (same.symm ▸ clean)).elim
  | cons h t =>
    have same : h = d := (List.cons.inj (show h :: (t ++ c :: tail) = d :: rest from
      eq.symm.trans first)).1
    exact passed d (same ▸ List.mem_cons_self) clean regular

#print axioms known
#print axioms ordered
end Makoto.S1.Raw.Full.Goal.WindowsMeaning.Specifications.Bounds
