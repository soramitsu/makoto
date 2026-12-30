import HostTypedMeaningPaths

/-! Obtain concrete integer lists from the loose logical carriers and
    the actual range hypotheses. A sequence binder is encoded as a slice
    and has no upper bound on its length. -/
namespace Makoto.S1.Raw.Full.Goal.WindowsMeaning.Transfer
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

abbrev byte := Ty.Int .U8
abbrev size := Ty.Int .Usize
abbrev slice := Ty.Slice byte
abbrev v (id : Nat) (ty : Ty) := Term.var (.free id ty)
abbrev buf := v 0 slice
abbrev pos := v 1 size
abbrev idx := v 1 .MathInt
abbrev elt := Term.var (.bound 0)

def allBytes : Term := .all 0 .MathInt
  (.imp (.le (.int 0) elt) (.imp (.lt elt (.len buf))
    (.and (.le (.int 0) (.get byte buf elt)) (.le (.get byte buf elt) (.int 255)))))

def covers : Term → Bool
  | .bin .and _ (.bin .and _ fact) => decide (fact = allBytes)
  | t => decide (t = allBytes)

def original (g : Obligation) (ty : Ty) :=
  g.binders.any (fun x => decide (x.id = 0 ∧ x.ty = slice)) &&
  g.binders.any (fun x => decide (x.id = 1 ∧ x.ty = ty)) &&
  g.hyps.any covers

def lower : Term := .and (.le (.int 0) pos) (.le pos (.int 18446744073709551615))
def upper : Term := .and (.lt pos (.len buf)) (.lt pos (.int 8))
def limits : Term := .and (.and (.le (.int 0) idx) (.lt idx (.len buf))) (.lt idx (.int 8))

def caller (g : Obligation) := original g size && decide (lower ∈ g.hyps ∧ upper ∈ g.hyps)
def body (g : Obligation) := original g .MathInt && decide (limits ∈ g.hyps)

def Typed (p : Program) (ρ : Valuation) (g : Obligation) :=
  ∀ x ∈ g.binders, Fit p false x.ty (ρ x.name)

variable {p : Program} {g : Obligation} {ρ : Valuation} {ty : Ty}

theorem listValue {d : Image} (fit : Fit p false slice d) :
    ∃ xs, d = row xs := by
  cases fit with
  | @slice _ vs _ all =>
    refine ⟨vs.map Image.num,?_⟩
    unfold row
    rw [List.map_map]
    apply congrArg (Image.node .list)
    conv => lhs; rw [← List.map_id (l := vs)]
    apply List.map_congr_left
    intro a mem
    cases all a mem
    rfl

theorem allGiven (fact : g.hyps.any covers = true) (hs : Given p ρ g.hyps) :
    @Term.holds (guarded p) p allBytes ρ := by
  letI : Meaning := guarded p
  obtain ⟨a,mem,known⟩ := List.any_eq_true.mp fact
  have good := hs a mem
  rw [covers.eq_def] at known
  split at known
  · rw [← of_decide_eq_true known]
    exact (Term.holdsAnd.mp (Term.holdsAnd.mp good).2).2
  · rw [← of_decide_eq_true known]
    exact good

theorem input (ok : original g ty = true) (typed : Typed p ρ g)
    (hs : Given p ρ g.hyps) :
    Fit p false ty (ρ (.free 1 ty)) ∧
    ∃ xs, ρ (.free 0 slice) = row xs ∧ BytesOK xs := by
  simp only [original,Bool.and_eq_true,List.any_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨a,ha,za,ta⟩,⟨b,hb,zb,tb⟩⟩,fact⟩ := ok
  have shape := typed a ha
  have index := typed b hb
  rw [Var.name,za,ta] at shape
  rw [Var.name,zb,tb] at index
  obtain ⟨xs,eq⟩ := listValue shape
  refine ⟨index,xs,eq,?_⟩
  intro i lo hi
  letI : Meaning := guarded p
  have all := Term.holdsAll.mp (allGiven (List.any_eq_true.mpr fact) hs) (.int i) .math
  have read : nth (Goal.default p byte) (row xs).children i = .int (Makoto.Seq.get xs i) :=
    readRow xs i
  simp only [Term.holdsImp,Term.holdsLe,Term.holdsLt,Term.holdsAnd,Term.valInt,
    Term.valGet,Term.valLen,Term.valVar,Valuation.with,Image.numInt] at all
  simp only [if_true,reduceCtorEq,if_false,eq,read,Image.numInt] at all
  exact all lo (by simpa [row,Makoto.Seq.len] using hi)

theorem callerInput (ok : caller g = true) (typed : Typed p ρ g) (hs : Given p ρ g.hyps) :
    ∃ xs i, ρ (.free 0 slice) = row xs ∧ ρ (.free 1 size) = .int i ∧ Inside xs i := by
  obtain ⟨shape,bounds⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨index,xs,bufEq,bytes⟩ := input shape typed hs
  obtain ⟨first,last⟩ := of_decide_eq_true bounds
  have lo := hs _ first
  have hi := hs _ last
  have term : ∃ i, ρ (.free 1 size) = .int i := by
    generalize ρ (.free 1 size) = d at index ⊢
    cases index
    exact ⟨_,rfl⟩
  obtain ⟨i,h⟩ := term
  refine ⟨xs,i,bufEq,h,bytes,?_⟩
  simp [lower,upper,bufEq,h,row,Makoto.Seq.len] at lo hi ⊢
  exact ⟨⟨lo.1,hi.1⟩,hi.2⟩

theorem bodyInput (ok : body g = true) (typed : Typed p ρ g) (hs : Given p ρ g.hyps) :
    ∃ xs i, ρ (.free 0 slice) = row xs ∧ ρ (.free 1 .MathInt) = .int i ∧ Inside xs i := by
  obtain ⟨shape,bounds⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨index,xs,bufEq,bytes⟩ := input shape typed hs
  have limit := hs _ (of_decide_eq_true bounds)
  have term : ∃ i, ρ (.free 1 .MathInt) = .int i := by
    generalize ρ (.free 1 .MathInt) = d at index ⊢
    cases index
    exact ⟨_,rfl⟩
  obtain ⟨i,h⟩ := term
  refine ⟨xs,i,bufEq,h,bytes,?_⟩
  simpa [limits,bufEq,h,row,Makoto.Seq.len] using limit

#print axioms input
#print axioms callerInput
#print axioms bodyInput
end Makoto.S1.Raw.Full.Goal.WindowsMeaning.Transfer
