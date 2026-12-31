import HostTypedMeaningSource

/-! Check the operands of the ledger update and the service's borrowed
    slice. A failed lookup uses the integer default. An update to an
    out-of-range index cannot introduce a new element. -/
namespace Makoto.S1.Raw.Full.Goal.WindowsMeaning.Bounded
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

def item (p : Schema.Program) (g : Obligation) (w : Width) : Term → Bool
  | .var (.free i (.Int t)) => decide (t = w.ty) && declares g i (.Int t) && strict p g i (.Int t)
  | .get (.Int t) a i => decide (t = w.ty) && base p g w a && number g i
  | _ => false

def bundle (p : Schema.Program) (g : Obligation) (w : Width) : Term → Bool
  | .set _ a i x => base p g w a && number g i && item p g w x
  | .loan a i j => base p g w a && number g i && number g j
  | a => base p g w a

variable {p : Schema.Program} {g : Obligation} {target : Meaning} {ρ σ : Valuation}
    {w : Width} {a : Term}

theorem element (facts : Facts p target g ρ) (env : Stable ρ σ)
    (ok : item p g w a = true) :
    ∃ n, InRange w n ∧ ∀ u, @Term.val u p a σ = .int n := by
  unfold item at ok
  split at ok <;> try contradiction
  · rename_i i t
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨rfl,dec⟩,seen⟩ := ok
    have shape : Fit p true (.Int w.ty) (ρ (.free i (.Int w.ty))) :=
      tight (t := .Int w.ty) facts (declared facts dec) seen
    generalize val : ρ (.free i (.Int w.ty)) = d at shape
    cases shape with
    | int bound =>
      exact ⟨_,fromRange (bound rfl),fun _ => (env _ _).trans val⟩
  · simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨rfl,buffer⟩,atIndex⟩ := ok
    obtain ⟨xs,all,read⟩ := basis facts env buffer
    obtain ⟨i,pos⟩ := index facts env atIndex
    refine ⟨_,get all i,fun u => ?_⟩
    rw [Term.valGet,read,pos,Image.numInt]
    exact lookup xs i w.ty p

theorem contents (facts : Facts p target g ρ) (env : Stable ρ σ)
    (ok : bundle p g w a = true) : Row p σ w a := by
  rw [bundle.eq_def] at ok
  split at ok
  · simp only [Bool.and_eq_true] at ok
    obtain ⟨xs,all,source⟩ := basis facts env ok.1.1
    obtain ⟨i,pos⟩ := index facts env ok.1.2
    obtain ⟨n,known,read⟩ := element facts env ok.2
    refine ⟨_,set all i known,fun u => ?_⟩
    rw [Term.valSet,source,pos,read,Image.numInt,write]
  · simp only [Bool.and_eq_true] at ok
    obtain ⟨xs,all,source⟩ := basis facts env ok.1.1
    obtain ⟨lo,first⟩ := index facts env ok.1.2
    obtain ⟨hi,last⟩ := index facts env ok.2
    refine ⟨_,loan all lo hi,fun u => ?_⟩
    unfold Term.val at *
    simp only [Term.sem,source,first,last,Image.numInt]
    exact part xs lo hi
  exact basis facts env ok

#print axioms element
#print axioms contents
end Makoto.S1.Raw.Full.Goal.WindowsMeaning.Bounded
