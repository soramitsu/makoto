import DataGoalGen
import DataGoalMeaning

/-! Independently checked call-site laws. Recognition uses the defining
    expressions in Core, never the spelling of a function or a lemma. -/
namespace Makoto.S1.Raw.Full.Goal.Law
open Schema
set_option autoImplicit false
set_option maxHeartbeats 4000000

def toggles : Spec → Bool
  | ⟨.Machine .BitXor .U32 [⟨.Local 0,_,_⟩,⟨.Local 1,_,_⟩],_,_⟩ => true
  | _ => false

def encodes : Spec → Bool
  | ⟨.SeqPush ⟨.SeqPush ⟨.SeqEmpty,_,_⟩
      ⟨.Binary .Mod ⟨.Local 0,_,_⟩ ⟨.Int "256",_,_⟩,_,_⟩,_,_⟩
      ⟨.Binary .Div ⟨.Local 0,_,_⟩ ⟨.Int "256",_,_⟩,_,_⟩,_,_⟩ => true
  | _ => false

def decodes : Spec → Bool
  | ⟨.Binary .Add ⟨.Local 0,_,_⟩
      ⟨.Binary .Mul ⟨.Int "256",_,_⟩ ⟨.Local 1,_,_⟩,_,_⟩,_,_⟩ => true
  | _ => false

def lookup (p : Program) (i : Nat) (args : List Nat) (test : Spec → Bool) : Bool :=
  p.specFns[i]?.any fun f => decide (f.params = args) && test f.body

variable {p : Program} {i j : Nat} {a b : Int} {M : Meaning}

theorem twice (fit : Fits false 32 a) :
    wordMean .BitXor .U32 (wordMean .BitXor .U32 a b) b = a := by
  have step (x y : Int) : wordMean .BitXor .U32 x y =
      value false (BitVec.ofInt 32 x ^^^ BitVec.ofInt 32 y) := by
    change wrap false 32 ((word 32 x ^^^ word 32 y : Nat) : Int) = _
    simp only [wordBits]
    exact ofWord _ _ (by simp)
  rw [step,step,reread,BitVec.xor_assoc,BitVec.xor_self,BitVec.xor_zero,Full.stored fit]

theorem toggleValue (eqs : Follows p M) (ok : lookup p i [0,1] toggles = true) (x y : Int) :
    @Meaning.value M i [.int x,.int y] = .int (wordMean .BitXor .U32 x y) := by
  simp only [lookup,Option.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨f,at',params,body⟩ := ok
  rw [(eqs i f _ at').1]
  unfold toggles at body
  split at body <;> try contradiction
  rename_i shape
  rw [shape]
  simp only [mean,View.given,params]
  rfl

theorem encodeValue (eqs : Follows p M) (ok : lookup p i [0] encodes = true) (x : Int) :
    @Meaning.value M i [.int x] = .node .list [.int (x % 256),.int (x / 256)] := by
  simp only [lookup,Option.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨f,at',params,body⟩ := ok
  rw [(eqs i f _ at').1]
  unfold encodes at body
  split at body <;> try contradiction
  rename_i shape
  rw [shape]
  simp only [mean,View.given,params]
  rw [show "256".toInt?.getD 0 = 256 by cbv]
  rfl

theorem decodeValue (eqs : Follows p M) (ok : lookup p j [0,1] decodes = true) (x y : Int) :
    @Meaning.value M j [.int x,.int y] = .int (x + 256*y) := by
  simp only [lookup,Option.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨f,at',params,body⟩ := ok
  rw [(eqs j f _ at').1]
  unfold decodes at body
  split at body <;> try contradiction
  rename_i shape
  rw [shape]
  simp only [mean,View.given,params]
  rw [show "256".toInt?.getD 0 = 256 by cbv]
  rfl


def toggleClaim (x : Term) (i : Nat) (k : Int) : Term :=
  let call := fun a => Term.app i (.cons a (.cons (.int k) .nil))
  (call (call x)).eq x

def roundTrip (x : Term) (i j : Nat) : Term :=
  let pair := Term.app i (.cons x .nil)
  (Term.app j (.cons (.get .MathInt pair (.int 0)) (.cons (.get .MathInt pair (.int 1)) .nil))).eq x

/-- Hints are untrusted. The test compares the entire goal with the chosen
    conclusion, including argument order and the second call's key. -/
inductive Hint where
  | xor (i : Nat) (k : Int)
  | pair (i j : Nat)

def suggest : Term → Option Hint
  | .bin .eq (.app j (.cons (.get _ (.app i _) _) _)) _ => some (.pair i j)
  | .bin .eq (.app i (.cons _ (.cons (.int k) _))) _ => some (.xor i k)
  | _ => none

def check (p : Program) (g : Obligation) (x : Var) : Hint → Bool
  | .xor i k =>
    lookup p i [0,1] toggles && decide ((Term.var x.name).range .U32 ∈ g.hyps) &&
      decide (g.claim = toggleClaim (.var x.name) i k)
  | .pair i j =>
    lookup p i [0] encodes && lookup p j [0,1] decodes &&
      decide (g.claim = roundTrip (.var x.name) i j)

def accepts (p : Program) (g : Obligation) : Bool :=
  decide (g.cls = .lemmaLaw) && (suggest g.claim).any fun h =>
    g.binders.any fun x => match x.ty with | .Int _ => check p g x h | _ => false

theorem valid [m : Meaning] {g : Obligation} (eqs : Follows p m) (ok : accepts p g = true) :
    g.Valid p := by
  intro ρ fit facts
  simp only [accepts,Bool.and_eq_true,Option.any_eq_true,List.any_eq_true] at ok
  obtain ⟨_,h,_,x,mem,good⟩ := ok
  have hx := fit x mem
  split at good <;> try contradiction
  rename_i t ty
  rw [ty] at hx
  generalize val : ρ x.name = d at hx
  cases hx with
  | @int _ n _ =>
    cases h with
    | xor i k =>
      simp only [check,Bool.and_eq_true,decide_eq_true_eq] at good
      obtain ⟨⟨fn,range⟩,claim⟩ := good
      have bounds := rangeHolds.mp (facts _ range)
      simp only [Term.valVar,val,Image.numInt,Data.inRange,Data.signed,Data.bits,if_false,
        Bool.false_eq_true,decide_eq_true_eq] at bounds
      rw [claim]
      simp only [toggleClaim, Term.holdsEq, Term.valApp, Term.valCons, Term.valNil, Term.valVar, val,
        Image.childrenNode, Term.valInt, toggleValue eqs fn]
      exact congrArg Image.int (twice bounds)
    | pair i j =>
      simp only [check,Bool.and_eq_true,decide_eq_true_eq] at good
      obtain ⟨⟨enc,dec⟩,claim⟩ := good
      rw [claim]
      simp only [roundTrip, Term.holdsEq, Term.valApp, Term.valCons, Term.valNil, Term.valVar, val,
        Image.childrenNode, Term.valGet, Term.valInt, Image.numInt, encodeValue eqs enc]
      change Meaning.value j [.int (n % 256),.int (n / 256)] = .int n
      rw [decodeValue eqs dec,Int.emod_add_mul_ediv]

#print axioms valid
end Makoto.S1.Raw.Full.Goal.Law
