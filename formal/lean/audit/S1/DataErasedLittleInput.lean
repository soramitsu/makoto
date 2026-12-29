import DataErasedLittleContract

/-! Construct the entry state for every byte list, offset and payload
    within the published bounds. No values for symbolic slots are inputs. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Little
open Schema Interleaved
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
attribute [local instance] words

def octet (x : UInt8) := number x.toNat .U8
def buffer (xs : List UInt8) := Value.node .array (xs.map octet)
def arguments (xs : List UInt8) (a : Nat) (x : Int) (ty : IntTy) :=
  [buffer xs,number a .Usize,number x ty]

variable {p : Program} {f : Func} {k a : Nat} {x : Int} {ty : IntTy} {xs : List UInt8}

theorem prepared (ok : bound p f k ty = true) (size : xs.length ≤ most p (.Int .U8))
    (space : a+k ≤ xs.length) (range : Data.inRange ty x = true) :
    Static.Admissible p f (arguments xs a x ty) ∧ Requires p f (arguments xs a x ty) := by
  have given := ok
  simp only [bound,Bool.and_eq_true,decide_eq_true_eq] at given
  obtain ⟨⟨⟨decl,_,_,s,b,c⟩,_⟩,_⟩ := given
  have small : xs.length < 2^64 := Nat.lt_of_le_of_lt size mostFits
  have offset : Data.inRange .Usize a = true := by
    simp [Data.inRange,Data.bits,Data.signed]; omega
  have typed : Full.fits p false 64 (.Slice (.Int .U8)) (buffer xs) = true := by
    simp [buffer,Full.fits,small,List.all_map,List.all_eq_true,octet,number,Data.inRange,Data.bits,Data.signed]
    intro j _
    have h : j.toNat < 256 := j.toBitVec.isLt
    omega
  constructor
  · refine ⟨by rw [exactParams decl]; rfl,?_,?_,?_⟩
    · intro i v d at' slot
      match i with
      | 0 =>
        simp [arguments] at at'
        rw [slot] at s
        have e := Option.some.inj s
        rw [e,← at']
        exact typed
      | 1 =>
        simp [arguments] at at'
        rw [slot] at b
        have e := Option.some.inj b
        simp [← at',e,number,Full.fits,offset]
      | 2 =>
        simp [arguments] at at'
        rw [slot] at c
        have e := Option.some.inj c
        simp [← at',e,number,Full.fits,range]
      | _+3 => simp [arguments] at at'
    · simp [arguments,buffer,octet,number,Value.live,Value.every,filled,List.all_map,List.all_eq_true]
    · have cleared : (xs.map octet).flatMap Value.owners = [] := by
        simp [List.flatMap_eq_nil_iff,octet,number,Value.owners,Kind.owns]
      simp [arguments,buffer,number,Value.owners,Kind.owns,cleared]
  · apply requires ok
    · intro i v d u at' slot eq
      match i with
      | 0 =>
        simp [arguments] at at'
        rw [slot] at s
        simp [eq] at s
        subst u
        simpa [← at',buffer,Value.children] using size
      | 1 => simp [slot,eq] at b
      | 2 => simp [slot,eq] at c
      | _+3 => simp [arguments] at at'
    · simp [inputs,arguments,buffer,number,image,label,Image.children]; omega

theorem actualResult {i n : Nat} {b : Budget} {out : Calls.Good} {args : List Value}
    (index : p.fns[i]? = some f) (ret : f.ret = .Int .Usize)
    (written : Written k args out.memory.live.store out.value)
    (run : Calls.Ensures p i args b n out) :
    out.value = number ((inputs args 1).num + k) .Usize := by
  obtain ⟨g,_,_,_,begins,_,_,_,_,_,fit,_⟩ := run
  have same := begins.2.1
  rw [index] at same
  cases same
  rw [ret] at fit
  have fit := Static.fitsHas fit
  have eq := written.1
  generalize ok : out.value = v at fit eq ⊢
  cases fit <;> try contradiction
  simp [image,label,Image.int] at eq
  rw [eq]; rfl

#print axioms prepared
#print axioms actualResult
end Makoto.S1.Raw.Full.Goal.Erased.Little
