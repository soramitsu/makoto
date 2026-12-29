import HostBufferFacts
import HostQuestionFixedFacts

/-! Give the reserved observation symbols an interpretation on byte
    sequences and scalar arguments. No algebraic property of any host
    operation is used. Ordinary specification slots keep their values. -/
namespace Makoto.S1.Raw.Full.HostQuestions.Fixed
open Schema Goal HostLive
set_option autoImplicit false
set_option maxHeartbeats 4000000

def inputImage : HostLive.Input → Image
  | .bytes bs => byteImage bs
  | .scalar z => .int z

/-- The same observation function interprets every occurrence of an
    operation on the same input tuple. -/
def Agrees (p : Schema.Program) (obs : Host.Observe Inputs) [Meaning] : Prop :=
  ∀ op ∈ operations, ∀ xs : Inputs, Meaning.value (slot p op) (xs.map inputImage) =
    byteImage (obs (HostDispatch.record op) xs)

private def decodeByte (x : Image) : Fin 256 :=
  ⟨x.num.toNat % 256,Nat.mod_lt _ (by decide)⟩

private def decodeInput : Image → HostLive.Input
  | .node .list xs => .bytes (xs.map decodeByte)
  | x => .scalar x.num

private theorem inputLaw (x : HostLive.Input) : decodeInput (inputImage x) = x := by
  cases x with
  | scalar z => rfl
  | bytes bs =>
    have back (b : Fin 256) : decodeByte (.int b.val) = b := by
      apply Fin.ext
      exact Nat.mod_eq_of_lt b.isLt
    simp [inputImage,byteImage,bytes,HostBuffers.integers,decodeInput,Function.comp_def,back]

/-- The choice of default for non-input images cannot affect an
    observation on a genuine argument tuple. -/
private def observeAt (p : Schema.Program) (obs : Host.Observe Inputs) (base : Meaning)
    (j : Nat) (xs : List Image) :=
    if p.specFns.length ≤ j then
      match operations[j-p.specFns.length]? with
      | some op => byteImage (obs (HostDispatch.record op) (xs.map decodeInput))
      | none => base.value j xs
    else base.value j xs

abbrev extend (p : Schema.Program) (obs : Host.Observe Inputs) (base : Meaning) : Meaning where
  truth := base.truth
  value := observeAt p obs base

theorem extendAgrees (p : Schema.Program) (obs : Host.Observe Inputs) (base : Meaning) :
    @Agrees p obs (extend p obs base) := by
  intro op member xs
  have exactOp : operations[operations.idxOf op]? = some op := by
    simp only [operations,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  change observeAt p obs base (slot p op) (xs.map inputImage) = _
  simp [observeAt,slot,exactOp,Function.comp_def,inputLaw]

theorem extendOriginal (p : Schema.Program) (obs : Host.Observe Inputs) (base : Meaning)
    {j : Nat} (original : j < p.specFns.length) (xs : List Image) :
    (extend p obs base).value j xs = base.value j xs := by
  change observeAt p obs base j xs = _
  simp [observeAt,Nat.not_le_of_gt original]

#print axioms extendAgrees
#print axioms extendOriginal
end Makoto.S1.Raw.Full.HostQuestions.Fixed
