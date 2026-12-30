import HostMixedReceiptExtension

/-! The evaluator computes only values independent of the
    interpretation of specification functions. Out-of-range indexed reads,
    unsupported expressions and missing inputs have no computed answer. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
open Ukehi

namespace Receipts.Consequences

abbrev Store := List (Name × Image)

def find (x : Name) : Store → Option Image
  | [] => none
  | (y,d) :: rest => if x = y then some d else find x rest

def Known (s : Store) (ρ : Valuation) : Prop :=
  ∀ x v, find x s = some v → ρ x = v

def put (s : Store) (x : Name) (d : Image) : Store :=
  (x,d) :: s

theorem updated {s : Store} {ρ : Valuation} (h : Known s ρ) (x : Name) (d : Image) :
    Known (put s x d) (ρ.with x d) := by
  intro y v yes
  by_cases same : y = x
  · simpa [put,find,Valuation.with,same] using yes
  · simpa [Valuation.with,same] using h y v (by simpa [put,find,same] using yes)

def atIndex (a i : Image) : Option Image :=
  if 0 ≤ i.num then a.children[i.num.toNat]? else none

theorem readIndex {a i v : Image} (good : atIndex a i = some v) (d : Image) :
    nth d a.children i.num = v := by
  unfold atIndex at good
  split at good
  · rename_i ok
    simp [nth,ok,good]
  contradiction

def read (s : Store) : Term → Option Image
  | .var x => find x s
  | .int n => some (.int n)
  | .nil => some (.node .list [])
  | .node _ l xs => return .node l (← read s xs).children
  | .cons a b => return .node .list ((← read s a) :: (← read s b).children)
  | .field _ j a => return ((← read s a).children[j]?).getD .unit
  | .update _ j a v => return .node .record ((← read s a).children.set j (← read s v))
  | .len a => return .int (← read s a).children.length
  | .neg a => return .int (-(← read s a).num)
  | .bin op a b => return .int (numeric op (← read s a).num (← read s b).num)
  | .get _ a i => do atIndex (← read s a) (← read s i)
  | .set _ a i v => return .node .list (Raw.Full.Goal.replace
      (← read s a).children (← read s i).num (← read s v))
  | .part a lo hi => return .node .list (slice (← read s a).children
      (← read s lo).num (← read s hi).num)
  | _ => none

variable [Meaning] {p : Schema.Program} {ρ : Valuation} {s : Store}

theorem evaluated (known : Known s ρ) {t : Term} {v : Image}
    (ok : read s t = some v) : t.val p ρ = v := by
  induction t generalizing v <;>
    simp only [read,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,reduceCtorEq] at ok <;> try contradiction
  case var x => exact known x v ok
  case int => exact ok
  case nil => exact ok
  case node ih | field ih | len ih | neg ih =>
    obtain ⟨x,h,rfl⟩ := ok
    simp only [Term.valNode,Term.valField,Term.valLen,Term.valNeg,ih h]
  case cons ih jh | update ih jh | bin ih jh =>
    obtain ⟨x,h,y,k,rfl⟩ := ok
    simp only [Term.valCons,Term.valUpdate,Term.valBin,ih h,jh k]
  case get ih jh =>
    obtain ⟨x,h,y,k,yes⟩ := ok
    rw [Term.valGet,ih h,jh k]
    exact readIndex yes _
  case set ih jh kh | part ih jh kh =>
    obtain ⟨x,h,y,k,z,b,rfl⟩ := ok
    simp only [Term.valSet,Term.valPart,ih h,jh k,kh b]

def extend (s : Store) : Term → Store
  | .bin .eq (.var x) t => match read s t with
    | some v => put s x v
    | none => s
  | _ => s

theorem learned (known : Known s ρ) {t : Term} (ok : t.holds p ρ) :
    Known (extend s t) ρ := by
  unfold extend
  split
  · rename_i x t
    split
    · rename_i v yes
      intro y w hit
      by_cases same : y = x
      · have eq : v = w := by simpa [put,find,same] using hit
        rw [same,← eq,← evaluated (p := p) known yes]
        exact ok
      exact known y w (by simpa [put,find,same] using hit)
    exact known
  exact known

theorem collected (ts : List Term) (known : Known s ρ) (ok : ∀ h ∈ ts, h.holds p ρ) :
    Known (ts.foldl extend s) ρ := by
  induction ts generalizing s with
  | nil => exact known
  | cons a as ih =>
    exact ih (learned known (ok a (by simp))) (fun b mem => ok b (List.mem_cons_of_mem _ mem))

end Receipts.Consequences

#print axioms Receipts.Consequences.updated
#print axioms Receipts.Consequences.readIndex
#print axioms Receipts.Consequences.evaluated
#print axioms Receipts.Consequences.learned
#print axioms Receipts.Consequences.collected
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
