import DataRankedFinitePackage
import DataRankedTrajectory

/-! Bound a helper and its callers by their actual outer machine
    operations. The finite sets used in the proofs are never built
    by the recognizer. All other expressions keep their Core meaning. -/

namespace Makoto.S1.Raw.Full.Goal.Ranked.Helpers
open Schema
open FiniteChain (Args words)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def leafBody : Spec → Bool
  | ⟨.Machine .BitXor .U64 [_,_],_,_⟩ => true
  | _ => false

def leaf (p : Program) (i : Nat) : Bool := p.specFns[i]?.any fun f =>
  leafBody f.body && FiniteChain.closed f.body

def parentBody (p : Program) : Spec → Bool
  | ⟨.Machine .BitNot .U64 [⟨.Call j _,.Int .U64,_⟩],_,_⟩ => leaf p j
  | _ => false

def parent (p : Program) (i : Nat) : Bool := p.specFns[i]?.any fun f =>
  parentBody p f.body && says (leaf p) f.body

def known (p : Program) (i : Nat) : Bool := leaf p i || parent p i

noncomputable def eval (p : Program) (M : Meaning) (i : Nat) (xs : Args) : Image :=
  match p.specFns[i]? with
  | none => .unit
  | some f => @mean M p (.given f xs) f.body

@[reducible] noncomputable def interpret (p : Program) (M : Meaning) : Meaning :=
  ⟨eval p M,fun i xs => (eval p M i xs).yes⟩

@[reducible] noncomputable def first (p : Program) := interpret p FiniteChain.empty
@[reducible] noncomputable def model (p : Program) := interpret p (first p)

variable {p : Program} {M : Meaning} {i : Nat} {e : Spec} {f : SpecFn}

theorem firstEval (ok : leaf p i = true) (hit : p.specFns[i]? = some f)
    (M : Meaning) (xs : Args) :
    @mean M p (.given f xs) f.body = eval p FiniteChain.empty i xs := by
  simp [leaf,hit] at ok
  rw [eval,hit]
  exact FiniteChain.stable ok.2 M _ _

theorem firstAgrees (p : Program) : Same (model p) (first p) (leaf p) := by
  intro i take
  obtain ⟨f,hit,_⟩ := (Option.any_eq_true ..).mp take
  have eq : eval p (first p) i = eval p FiniteChain.empty i := by
    funext xs
    rw [eval,hit]
    exact firstEval take hit _ _
  exact ⟨eq,funext fun xs => congrArg Image.yes (congrFun eq xs)⟩

theorem supplied (same : Same M (model p) (known p)) : Extend.Holds p (known p) M := by
  have agree : Same M (first p) (leaf p) := by
    intro j ok
    obtain ⟨a,b⟩ := same j (by simp [known,ok])
    obtain ⟨c,d⟩ := firstAgrees p j ok
    exact ⟨a.trans c,b.trans d⟩
  intro i f xs hit take
  obtain ⟨v,t⟩ := same i take
  have eq : @mean M p (.given f xs) f.body = eval p (first p) i xs := by
    rw [eval,hit]
    rcases Bool.or_eq_true_iff.mp take with l | r
    · exact (firstEval l hit _ _).trans (firstEval l hit _ _).symm
    · simp [parent,hit] at r
      exact agree.mean f.body _ r.2
  rw [eq,v,t]
  exact ⟨rfl,Iff.rfl⟩

theorem leafBound (ok : leaf p i = true) (xs : Args) :
    @Meaning.value (first p) i xs ∈ words 64 := by
  obtain ⟨f,hit,valid⟩ := (Option.any_eq_true ..).mp ok
  have check := (Bool.and_eq_true_iff.mp valid).1
  change eval p FiniteChain.empty i xs ∈ _
  simp only [eval,hit]
  generalize f.body = raw at check ⊢
  unfold leafBody at check
  split at check <;> try contradiction
  exact FiniteChain.contained 64 _

def inverted (x : Image) : Image := .int (wordMean .BitNot .U64 x.num 0)

theorem bounded (ok : parent p i = true) (xs : Args) :
    @Meaning.value (model p) i xs ∈ (words 64).map inverted := by
  obtain ⟨f,hit,valid⟩ := (Option.any_eq_true ..).mp ok
  have check := (Bool.and_eq_true_iff.mp valid).1
  change eval p (first p) i xs ∈ _
  simp only [eval,hit]
  generalize f.body = raw at check ⊢
  unfold parentBody at check
  split at check <;> try contradiction
  have word : isBool p (.Int .U64) = false := rfl
  simp only [mean,word,if_false,Bool.false_eq_true,reduceCtorEq]
  exact List.mem_map.mpr ⟨_,leafBound check _,rfl⟩

#print axioms firstAgrees
#print axioms supplied
#print axioms leafBound
#print axioms bounded
end Makoto.S1.Raw.Full.Goal.Ranked.Helpers
