import HostLoopJoin

/-! A singleton measure bounds the number of normal loop back edges.
    For a difference of two usize locals the same bound works at every
    entry, across every host reply. A final test or return still costs time. -/
namespace Makoto.S1.HostLive.StaticFlow.Wrapper
open Schema Raw Full Goal
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

variable {p : Schema.Program} {f : Func} {args : List Full.Value} {head body tail : Block}
  {s : Store} {cond : Schema.Operand} {site : Nat} {sp : Schema.Span} {hints : Bool}
  {invs : List Clause} {dec : List Spec} {R : Store → Prop}

private def usizeLocal (f : Func) (l : Nat) : Bool :=
  (f.locals[l]?).any fun d => decide (d.ty = .Int .Usize)

/-- The released measure for send_all is the requested length minus
    the number of bytes sent. Check both lifted locals and their types. -/
def diffMeasure (f : Func) : List Spec → Bool
  | [⟨.Binary .Sub
        ⟨.Lift ⟨.Local i,.Int .Usize,_⟩,.MathInt,_⟩
        ⟨.Lift ⟨.Local j,.Int .Usize,_⟩,.MathInt,_⟩,.MathInt,_⟩] =>
    usizeLocal f i && usizeLocal f j
  | _ => false

/-- Less allows the final value to be negative. Charging the old
    nonnegative value plus one includes the last such decrease. -/
private def credit (xs : List Int) : Nat := (xs.headD 0 + 1).toNat

private theorem drops {xs ys : List Int} (one : ys.length = 1)
    (down : Goal.Less xs ys) : credit xs < credit ys := by
  cases down with
  | head low less len =>
    simp [credit]
    omega
  | @tail _ _ rest down =>
    have : rest = [] := List.length_eq_zero_iff.mp (by simpa using one)
    subst rest
    contradiction

variable [Meaning]

private theorem valueAt {l : Nat} {ℓ : Nat → Nat} {ρ : Valuation} {σ : Sym}
    (h : Holds p f ℓ ρ σ s) (typed : usizeLocal f l = true) (ini : Nat → Image) :
    0 ≤ ((σ.view p ρ ini).cur l).num ∧ ((σ.view p ρ ini).cur l).num < 2^64 := by
  obtain ⟨d,slot,ty⟩ := (Option.any_eq_true ..).mp typed
  have type := of_decide_eq_true ty
  cases eq : σ.at l with
  | none => simp [Sym.view,eq,Image.unit,Image.num]
  | some t =>
    obtain ⟨_,_,here,_,fit,_⟩ := h.sim l t eq
    rw [slot] at here
    cases here
    rw [type] at fit
    simp only [Sym.view,eq,Option.map_some,Option.getD_some]
    generalize t.val p ρ = value at fit ⊢
    cases fit with
    | int valid =>
      simpa [Data.inRange,Data.bits,Data.signed] using (valid rfl)

private theorem initialCredit {ℓ : Nat → Nat} {ρ : Valuation} {σ : Sym}
    (h : Holds p f ℓ ρ σ s) (ok : diffMeasure f dec = true) (ini : Nat → Image) :
    dec.length = 1 ∧
      credit (dec.map fun e => (mean p (σ.view p ρ ini) e).num) ≤ 2^64 := by
  unfold diffMeasure at ok
  split at ok <;> try contradiction
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ok
  have upper := (valueAt h left ini).2
  have lower := (valueAt h right ini).1
  refine ⟨rfl,?_⟩
  simp only [credit,List.map_cons,List.map_nil,List.headD_cons,mean,meanBinary,
    intOp,numeric,Image.numInt]
  omega

theorem loopRank
    (left : Pending p f args (⟨.While head cond invs dec body hints,site,sp⟩::tail) s R)
    (finite : f.mayDiverge = false) (bounded : diffMeasure f dec = true) :
    ∃ I : Nat → Store → Prop, I (2^64) s ∧ ∀ m u, I m u → Pending p f args head u (fun t =>
      Goal.stays cond = true ∧ ∀ v : Bool, Full.readOperand t cond = some (Full.bit v,t) →
        if v then Pending p f args body t (fun z => ∃ k, k < m ∧ I k z)
        else Pending p f args tail t R) := by
  obtain ⟨W,⟨ℓ,ρ,σ,ms,h,start,init⟩,advance⟩ := loopPlan left
  let I := fun m u => ∃ ns, W ns u ∧ ns.length = 1 ∧ credit ns ≤ m
  refine ⟨I,⟨ms,start,?_⟩,?_⟩
  · obtain ⟨one,le⟩ := initialCredit h bounded (Goal.inputs args)
    rw [init finite,List.length_map]
    exact ⟨one,le⟩
  rintro m u ⟨ns,ready,one,le⟩
  apply (advance ns u ready).afterNormal
  rintro t ⟨stay,checked⟩
  refine ⟨stay,?_⟩
  intro v read
  have chosen := checked v read
  cases v
  · exact chosen
  · simp only [if_true] at chosen ⊢
    apply chosen.afterNormal
    rintro z ⟨ys,lowered,next⟩
    have down := lowered finite
    exact ⟨credit ys,Nat.lt_of_lt_of_le (drops one down) le,
      ys,next,(lessLength down).trans one,Nat.le_refl _⟩

#print axioms loopRank
end Makoto.S1.HostLive.StaticFlow.Wrapper
