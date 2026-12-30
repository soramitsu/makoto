import HostTypedMeaningLedger
import HostTypedMeaningTotal

/-! Distinguish the released functions, with sequence domain guards,
    from the unrestricted equations used in the Core proof. Grounded
    tables need no restriction. The three other shapes identify every
    recursive occurrence and its source argument domain. -/
namespace Makoto.S1.Raw.Full.Goal.WindowsMeaning
open Schema
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

inductive Table where
  | acyclic | sum | total | service
  deriving DecidableEq, Repr

def echo (p : Program) : Bool :=
  EchoModel.check p && p.specFns[1]?.any fun g =>
    match g.body.kind with
    | .Binary .And .. => true
    | _ => false

def accepts (p : Program) : Table → Bool
  | .acyclic => grounded p id && p.specFns.all (!·.recursive)
  | .sum => ledger p
  | .total => workspace p
  | .service => echo p

def select (p : Program) : Option Table :=
  [Table.acyclic,.sum,.total,.service].find? (accepts p)

/-- These are the arguments for which the two interpretations are
    compared. The byte and word tests quantify over every list index.
    The service uses the released Echo definitions directly. -/
def Domain : Table → Nat → List Image → Prop
  | .acyclic,_,_ => True
  | .sum,0,vs => ∃ xs, WordsOK xs ∧ vs = [row xs]
  | .total,0,vs => ∃ a b, vs = [a,b]
  | .total,1,vs => ∃ xs i, Inside xs i ∧ vs = [row xs,.int i]
  | .service,0,vs => ∃ xs i, BytesOK xs ∧ vs = [row xs,.int i]
  | .service,1,vs => ∃ xs, BytesOK xs ∧ vs = [row xs]
  | _,_,_ => False

def elements (v : Image) := v.children.map Image.num

theorem elementsRow (xs : List Int) : elements (row xs) = xs := by
  simp [elements,row,List.map_map,Function.comp_def]

open MakotoPkg.m_echo in
noncomputable def value (p : Program) : Table → Nat → List Image → Image
  | .acyclic,i,args => @Meaning.value (meaning p id) i args
  | .sum,0,[s] => .int (guardedSum (elements s))
  | .total,0,[a,b] => .int (WorkspaceModel.add8 a.num b.num)
  | .total,1,[s,i] => .int (guardedTotal (elements s) i.num)
  | .service,0,[s,i] => .int (sf_decimal (elements s) i.num)
  | .service,1,[s] => judged (sf_valid_port (elements s))
  | _,_,_ => .unit

@[reducible] noncomputable def interpretation (p : Program) (t : Table) : Meaning :=
  ⟨value p t,fun i vs => (value p t i vs).yes⟩

variable {p : Program} {t : Table}

theorem selected (ok : select p = some t) : accepts p t = true :=
  List.find?_some ok

theorem existsModel (ok : accepts p t = true) : ∃ m, Follows p m := by
  cases t with
  | acyclic => exact ⟨_,meaningFollows (Bool.and_eq_true_iff.mp ok).1⟩
  | sum => exact ⟨_,SumLaw.follows (Bool.and_eq_true_iff.mp ok).1⟩
  | total => exact ⟨_,WorkspaceModel.follows (Bool.and_eq_true_iff.mp ok).1⟩
  | service =>
    simp only [accepts,echo,EchoModel.check,Bool.and_eq_true] at ok
    exact ⟨_,Countdown.follows ok.1.1.1.2⟩

/-- The equations used in the release give a definite zero when a
    recursive declaration is applied outside its emitted guard. -/
theorem fallback (p : Program) :
    (∀ xs, ¬ WordsOK xs → value p .sum 0 [row xs] = .int 0) ∧
    (∀ xs i, ¬ Inside xs i → value p .total 1 [row xs,.int i] = .int 0) ∧
    (∀ xs i, ¬ BytesOK xs → value p .service 0 [row xs,.int i] = .int 0) := by
  refine ⟨fun xs bad => ?_,fun xs i bad => ?_,fun xs i bad => ?_⟩
  · rw [value,elementsRow,outsideSum xs bad]
  · rw [value,elementsRow,Image.numInt,outsideTotal xs i bad]
  unfold BytesOK Within at bad
  rw [value,elementsRow,Image.numInt,MakotoPkg.m_echo.sf_decimal,dif_neg bad]

#print axioms selected
#print axioms existsModel
#print axioms fallback
end Makoto.S1.Raw.Full.Goal.WindowsMeaning
