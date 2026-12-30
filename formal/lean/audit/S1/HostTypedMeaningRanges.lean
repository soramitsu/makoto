import HostTypedMeaningCarrier

/-! Recover width bounds from actual declarations and checked type
    hypotheses. A quantifier or match can only change a bound variable.
    The original free names and their range facts remain available. -/
namespace Makoto.S1.Raw.Full.Goal.WindowsMeaning.Bounded
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

abbrev var (i : Nat) (t : Schema.Ty) := Term.var (.free i t)

def Stable (ρ σ : Valuation) := ∀ i t, σ (.free i t) = ρ (.free i t)

structure Facts (p : Schema.Program) (target : Meaning) (g : Obligation)
    (ρ : Valuation) : Prop where
  typed : Typed p ρ g
  given : ∀ h ∈ g.hyps, @Term.holds target p h ρ

def declares (g : Obligation) (i : Nat) (t : Schema.Ty) :=
  g.binders.any fun x => decide (x.id = i ∧ x.ty = t)

def strict (p : Schema.Program) (g : Obligation) (i : Nat) (t : Schema.Ty) :=
  (wf p t (var i t)).any (fun ws => ws.all (fun h => decide (h ∈ g.hyps)))

def bounds (w : Width) (a : Term) : Term :=
  let x := Term.var (.bound 0)
  .all 0 .MathInt (.imp (.le (.int 0) x) (.imp (.lt x (.len a))
    (.and (.le (.int 0) (.get (.Int w.ty) a x)) (.le (.get (.Int w.ty) a x) (.int w.top)))))

def width (w : Width) : Schema.Ty → Bool
  | .Slice (.Int t) | .Array (.Int t) _ | .Seq (.Int t) => decide (t = w.ty)
  | _ => false

def localRow (p : Schema.Program) (g : Obligation) (w : Width) (i : Nat) (t : Schema.Ty) :=
  width w t && declares g i t &&
    (decide (bounds w (var i t) ∈ g.hyps) || strict p g i t)

variable {p : Schema.Program} {g : Obligation} {target : Meaning} {ρ σ : Valuation}
    {w : Width} {i : Nat} {t : Schema.Ty} {d : Image}

theorem declared (facts : Facts p target g ρ) (ok : declares g i t = true) :
    Fit p false (carrier t) (ρ (.free i t)) := by
  obtain ⟨x,mem,c⟩ := List.any_eq_true.mp ok
  obtain ⟨a,b⟩ := of_decide_eq_true c
  have hit := facts.typed x mem
  rwa [Var.name,a,b] at hit

theorem tight (facts : Facts p target g ρ) (fit : Fit p false t (ρ (.free i t)))
    (ok : strict p g i t = true) : Fit p true t (ρ (.free i t)) := by
  letI : Meaning := target
  obtain ⟨ws,found,all⟩ := (Option.any_eq_true ..).mp ok
  apply (wfRight (ρ := ρ) found rfl fit).mp
  exact fun h mem => facts.given h (of_decide_eq_true (List.all_eq_true.mp all h mem))

theorem listFit {flag : Bool} (good : width w t = true)
    (shape : Fit p flag (carrier t) d) :
    ∃ xs, d = row xs ∧ (flag = true → All w xs) := by
  have packed : ∃ vs, d = .node .list vs ∧ ∀ x ∈ vs, Fit p flag (.Int w.ty) x := by
    unfold width at good
    split at good <;> try contradiction
    all_goals
      cases of_decide_eq_true good
      cases shape
      exact ⟨_,rfl,by assumption⟩
  obtain ⟨vs,rfl,all⟩ := packed
  refine ⟨vs.map Image.num,?_,?_⟩
  · unfold row
    rw [List.map_map]
    apply congrArg (Image.node .list)
    conv => lhs; rw [← List.map_id (l := vs)]
    apply List.map_congr_left
    intro x mem
    cases all x mem
    rfl
  intro yes n inside
  obtain ⟨x,mem,rfl⟩ := List.mem_map.mp inside
  cases all x mem with
  | int hit => exact fromRange (hit yes)

theorem ranged (facts : Facts p target g ρ)
    (ok : localRow p g w i t = true) :
    ∃ xs, ρ (.free i t) = row xs ∧ All w xs := by
  letI : Meaning := target
  simp only [localRow,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨kind,binder⟩,pass⟩ := ok
  have loose := declared facts binder
  rcases pass with seq | wfCase
  · obtain ⟨xs,identity,_⟩ := listFit kind loose
    refine ⟨xs,identity,fromWithin ?_⟩
    intro j lo hi
    have all := Term.holdsAll.mp (facts.given _ seq) (.int j) .math
    simp only [Term.holdsImp,Term.holdsLe,Term.holdsLt,Term.holdsAnd,Term.valInt,
      Term.valGet,Term.valLen,Term.valVar,Valuation.with,Image.numInt] at all
    simp only [if_true,reduceCtorEq,if_false,identity,lookup,Image.numInt] at all
    exact all lo (by simpa [row,Makoto.Seq.len] using hi)
  have same : carrier t = t := by
    cases t <;> try rfl
    simp [strict,wf,condition,conds] at wfCase
  rw [same] at loose
  have fit := tight facts loose wfCase
  obtain ⟨xs,identity,all⟩ := listFit (d := ρ (.free i t)) (p := p) (flag := true) kind (by rw [same]; exact fit)
  exact ⟨xs,identity,all rfl⟩

#print axioms declared
#print axioms tight
#print axioms listFit
#print axioms ranged
end Makoto.S1.Raw.Full.Goal.WindowsMeaning.Bounded
