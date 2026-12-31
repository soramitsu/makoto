import HostProjectedEnsurePackage
import HostTypedDemandEvidence

/-! The generator fills the local store by a left fold. Equation
    semantics use the first matching parameter instead. Distinct names
    connect the two even when the parameter list is out of order. -/
namespace Makoto.S1.HostReserve.Projected.Applied
open Schema Raw Full
open Goal.WindowsMeaning
open Goal.WindowsMeaning.Specifications
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {ρ : Goal.Valuation} {u : Goal.View}
    {E : Goal.Env} {S T : Goal.Scope} {ds : List Goal.Duty} {xs : List Spec} {i : Nat}
    {g : SpecFn} {term : Goal.Term} {ts : List Goal.Term} {b : SpecBinOp}
    {e x y : Spec} {ty : Schema.Ty} {sp : Schema.Span} {m : Goal.Meaning}

def place (start : List (Option Goal.Term)) (ids : List Nat) (ts : List Goal.Term) :=
  (ids.zip ts).foldl (fun c x => c.set x.1 (some x.2)) start

def given (g : SpecFn) (term : Goal.Term) : Goal.Env :=
  let a := place (List.replicate g.locals.length none) g.params term.unchain
  ⟨a,a,none,[]⟩

variable {start : List (Option Goal.Term)} {ids : List Nat}

theorem outside (miss : i ∉ ids) :
    (place start ids ts)[i]? = start[i]? := by
  induction ids generalizing start ts with
  | nil => simp [place]
  | cons k rest ih =>
    cases ts with
    | nil => simp [place]
    | cons a as' =>
      simp only [List.mem_cons,not_or] at miss
      change (place (start.set k (some a)) rest as')[i]? = _
      rw [ih miss.2,List.getElem?_set,if_neg (Ne.symm miss.1)]

variable [Goal.Meaning]

theorem inside (distinct : ids.Nodup) (empty : start[i]? ≠ some (some term))
    (hit : (place start ids ts)[i]? = some (some term)) :
    (ids.zip (ts.map fun t => t.val p ρ)).lookup i = some (term.val p ρ) := by
  induction ids generalizing start ts with
  | nil => exact (empty (by simpa [place] using hit)).elim
  | cons k rest ih =>
    cases ts with
    | nil => exact (empty (by simpa [place] using hit)).elim
    | cons a as' =>
      obtain ⟨fresh,free⟩ := List.nodup_cons.mp distinct
      change (place (start.set k (some a)) rest as')[i]? = _ at hit
      by_cases eq : k = i
      · subst k
        rw [outside fresh,List.getElem?_set,if_pos rfl] at hit
        split at hit <;> try contradiction
        cases hit
        simp
      have old : (start.set k (some a))[i]? ≠ some (some term) := by
        rw [List.getElem?_set,if_neg eq]
        exact empty
      have ne : (i == k) = false := by simp [Ne.symm eq]
      simpa [List.lookup_cons,ne] using ih free old hit

theorem chain (shown : Goal.Shows p ρ E u) (made : Goal.renderAll p E xs = some term) :
    term.unchain.map (fun t => t.val p ρ) = Goal.means p u xs := by
  induction xs generalizing term with
  | nil => cases made; rfl
  | cons x xs ih =>
    simp only [Goal.renderAll,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at made
    obtain ⟨a,left,b,right,rfl⟩ := made
    have first : a.val p ρ = Goal.mean p u x := Goal.renders x shown left
    simp only [Goal.Term.unchain,List.map_cons,first,ih right,Goal.means]

theorem bind (shown : Goal.Shows p ρ E u) (made : Goal.renderAll p E xs = some term)
    (distinct : g.params.Nodup) :
    Goal.Shows p ρ (given g term) (.given g (Goal.means p u xs)) := by
  have slot : ∀ i a, (given g term).cur[i]? = some (some a) →
      a.val p ρ = (Goal.View.given g (Goal.means p u xs)).cur i := by
    intro i a seen
    have none : (List.replicate g.locals.length (none : Option Goal.Term))[i]? ≠
        some (some a) := by simp [List.getElem?_replicate]
    have eq := inside (p:=p) (ρ:=ρ) (ts:=term.unchain) distinct none seen
    rw [chain shown made] at eq
    simp [Goal.View.given,eq]
  refine ⟨slot,slot,?_,?_⟩
  · intro _ eq; cases eq
  intro _ _ eq; cases eq

#print axioms outside
#print axioms inside
#print axioms chain
#print axioms bind
end Makoto.S1.HostReserve.Projected.Applied
