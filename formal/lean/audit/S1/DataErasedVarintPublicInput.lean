import DataErasedVarintPublicPost

/-! Derive admissibility and source preconditions for arbitrary byte
    slices. The reader can start with a truncated or malformed value. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Varint.Public
open Schema Little Interleaved
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 8192
attribute [local instance] wire

def putArgs (xs : List UInt8) (a : Nat) (u : UInt64) :=
  Little.arguments xs a u.toNat .U64

def readArgs (xs : List UInt8) (e a : Nat) (c : Bool) :=
  [buffer xs,Full.number e .Usize,Full.number a .Usize,bit c]

variable {p : Program} {f : Func} {xs : List UInt8} {a e : Nat} {u : UInt64} {c : Bool}

theorem bufferFits (small : xs.length < 2^64) :
    Full.fits p false 64 (.Slice (.Int .U8)) (buffer xs) = true := by
  simp [buffer,Full.fits,small,List.all_map,List.all_eq_true,octet,Full.number,
    Data.inRange,Data.bits,Data.signed]
  intro j _
  have h : j.toNat < 256 := j.toBitVec.isLt
  omega

theorem bufferCleared (xs : List UInt8) : (buffer xs).owners = [] := by
  have cleared : (xs.map octet).flatMap Value.owners = [] := by
    simp [List.flatMap_eq_nil_iff,octet,Full.number,Value.owners,Kind.owns]
  simp [buffer,Value.owners,Kind.owns,cleared]

theorem offset {k : Nat} (h : k < 2^64) : Data.inRange .Usize k = true := by
  simp [Data.inRange,Data.bits,Data.signed]
  omega

theorem putReady (ok : writer (project p) f = true) (big : wide (project p) = true)
    (small : xs.length < 2^64) (space : (a : Int)+width u.toNat ≤ xs.length) :
    Static.Admissible p f (putArgs xs a u) ∧
    Requires (project p) (Table.layout f) (putArgs xs a u) := by
  simp only [writer,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨decl,_,_,bs,b,d⟩,req⟩,_⟩ := ok
  have positive := Varint.bound u.toNat
  have off := offset (k := a) (by omega)
  have val : Data.inRange .U64 u.toNat = true := by
    have h := u.toNat_lt
    simp [Data.inRange,Data.bits,Data.signed]
    omega
  unfold putArgs Little.arguments
  constructor
  · refine ⟨by rw [exactParams decl];rfl,?_,?_,?_⟩
    · intro i v l hit at'
      match i with
      | 0 =>
        simp at hit
        rw [at'] at bs
        rw [Option.some.inj bs,← hit]
        exact bufferFits small
      | 1 =>
        simp at hit
        rw [at'] at b
        simp [← hit,Option.some.inj b,Full.number,Full.fits,off]
      | 2 =>
        simp at hit
        rw [at'] at d
        simp [← hit,Option.some.inj d,Full.number,Full.fits,val]
      | _+3 => simp at hit
    · simp [buffer,octet,Full.number,Value.live,Value.every,filled,List.all_map,List.all_eq_true]
    · simp only [List.flatMap_cons,bufferCleared,List.nil_append]
      simp [Value.owners,Full.number,Kind.owns]
  · refine ⟨?_,(matched req).mpr ?_⟩
    · intro i v l ty hit at' eq
      change f.locals[i]? = some l at at'
      match i with
      | 0 =>
        simp at hit
        simp [at',eq] at bs
        subst ty
        simp [← hit,buffer,Value.children,most,big]
        omega
      | 1 => simp [at',eq] at b
      | 2 => simp [at',eq] at d
      | _+3 => simp at hit
    · simpa [capacity,x,assign,Little.add,numeric,valSize,inputs,buffer,
        Full.number,image,label,Image.num,Image.children] using space

theorem readReady (ok : reader (project p) f = true) (big : wide (project p) = true)
    (small : xs.length < 2^64) (start : a ≤ e) (end' : e ≤ xs.length) :
    Static.Admissible p f (readArgs xs e a c) ∧
    Requires (project p) (Table.layout f) (readArgs xs e a c) := by
  simp only [reader,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨decl,_,_,bs,b,d,t⟩,req⟩,_⟩ := ok
  have off := offset (k := a) (by omega)
  have limit := offset (k := e) (by omega)
  unfold readArgs
  constructor
  · refine ⟨by rw [paramsOf decl];rfl,?_,?_,?_⟩
    · intro i v l hit at'
      match i with
      | 0 =>
        simp at hit
        rw [at'] at bs
        rw [Option.some.inj bs,← hit]
        exact bufferFits small
      | 1 =>
        simp at hit
        rw [at'] at b
        simp [← hit,Option.some.inj b,Full.number,Full.fits,limit]
      | 2 =>
        simp at hit
        rw [at'] at d
        simp [← hit,Option.some.inj d,Full.number,Full.fits,off]
      | 3 =>
        simp at hit
        rw [at'] at t
        simp [← hit,Option.some.inj t,bit,Full.fits]
      | _+4 => simp at hit
    · simp [buffer,octet,Full.number,bit,Value.live,Value.every,filled,List.all_map,List.all_eq_true]
    · simp only [List.flatMap_cons,bufferCleared,List.nil_append]
      simp [Value.owners,Full.number,bit,Kind.owns]
  · refine ⟨?_,(matched req).mpr ?_⟩
    · intro i v l ty hit at' eq
      change f.locals[i]? = some l at at'
      match i with
      | 0 =>
        simp at hit
        simp [at',eq] at bs
        subst ty
        simp [← hit,buffer,Value.children,most,big]
        omega
      | 1 => simp [at',eq] at b
      | 2 => simp [at',eq] at d
      | 3 => simp [at',eq] at t
      | _+4 => simp at hit
    · simp [positions,Varint.fits,x,assign,inputs,buffer,
        Full.number,image,label,Image.num,Image.children]
      omega

#print axioms putReady
#print axioms readReady
end Makoto.S1.Raw.Full.Goal.Erased.Varint.Public
