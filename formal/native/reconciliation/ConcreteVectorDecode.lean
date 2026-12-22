import ConcreteVectorBits

/-! Decoder arguments for the three shared SIMD conversion loops. -/
namespace NiuePay.ConcreteVectorDecode
open NiuePay.ConcreteVector NiuePay.ConcreteVectorBits
set_option autoImplicit false
set_option maxHeartbeats 2000000

inductive Kind where
  | bulk | away | fromInt
  deriving DecidableEq

structure Shape where
  kind : Kind
  half : Bool
  scalar : Bool
  deriving DecidableEq

structure Fields where
  sz : Bool
  q : Bool
  u : Bool
  o1 : Bool
  o2 : Bool
  deriving DecidableEq

structure Size where
  width : Nat
  data : Nat
  elements : Nat
  deriving DecidableEq

structure Args where
  size : Size
  dest : Nat
  source : Nat
  rounding : Option Nat
  unsigned : Bool
  deriving DecidableEq

abbrev RegNo := BitVec 5

def sailSize (half scalar sz q : Bool) : Option Size :=
  if !half && !scalar && sz && !q then none else
  let w := if half then 16 else 32 * 2^sz.toNat
  let d := if scalar then w else if q then 128 else 64
  some ⟨w,d,if scalar then 1 else d/w⟩

def pair (h l : Bool) : BitVec 64 :=
  (BitVec.ofNat 64 h.toNat <<< 1) ||| BitVec.ofNat 64 l.toNat

def cSize (half scalar sz q : Bool) : Option Size :=
  if !half && !scalar && pair sz q == 2 then none else
  let w : BitVec 64 := if half then 16 else 32#64 <<< sz.toNat
  let d : BitVec 64 := if scalar then w else if q.toNat = 1 then 128 else 64
  let count := if scalar then 1 else d.toNat/w.toNat
  some ⟨w.toNat,d.toNat,(BitVec.ofNat 64 count).toNat⟩

def sailMode (k : Kind) (o1 o2 : Bool) : Option Nat :=
  match k with
  | .bulk => some (2*o1.toNat + o2.toNat)
  | .away => some 4
  | .fromInt => none

def cMode (k : Kind) (o1 o2 : Bool) : Option Nat :=
  match k with
  | .bulk =>
    let x := pair o1 o2
    if x = 0 then some 0 else if x = 1 then some 1 else
    if x = 2 then some 2 else if x = 3 then some 3 else none
  | .away => some 4
  | .fromInt => none

def sail (shape : Shape) (f : Fields) (rd rn : RegNo) : Option Args :=
  (sailSize shape.half shape.scalar f.sz f.q).map
    (fun size => ⟨size,rd.toNat,rn.toNat,sailMode shape.kind f.o1 f.o2,f.u⟩)

def emitted (shape : Shape) (f : Fields) (rd rn : RegNo) : Option Args :=
  (cSize shape.half shape.scalar f.sz f.q).map
    (fun size => ⟨size,(rd.setWidth 64).toNat,(rn.setWidth 64).toNat,
      cMode shape.kind f.o1 f.o2,f.u.toNat == 1⟩)

theorem sizes (half scalar sz q : Bool) :
    cSize half scalar sz q = sailSize half scalar sz q := by
  cases half <;> cases scalar <;> cases sz <;> cases q <;> decide

theorem modes (k : Kind) (o1 o2 : Bool) : cMode k o1 o2 = sailMode k o1 o2 := by
  cases k <;> cases o1 <;> cases o2 <;> decide

theorem registers (r : RegNo) : (r.setWidth 64).toNat = r.toNat ∧ r.toNat ≤ 31 := by
  have h := r.isLt
  rw [BitVec.toNat_setWidth]
  omega

theorem decode (shape : Shape) (f : Fields) (rd rn : RegNo) :
    emitted shape f rd rn = sail shape f rd rn := by
  have h : (f.u.toNat == 1) = f.u := by cases f.u <;> decide
  rw [emitted,sail,sizes]
  simp only [modes,(registers rd).1,(registers rn).1,h]

theorem undefined (shape : Shape) (f : Fields) (rd rn : RegNo) :
    emitted shape f rd rn = none ↔
    (shape.half = false ∧ shape.scalar = false ∧ f.sz = true ∧ f.q = false) := by
  rw [decode]
  simp [sail,sailSize,and_assoc]

theorem geometry (half scalar sz q : Bool) (size : Size)
    (h : sailSize half scalar sz q = some size) :
    (size.width = 16 ∨ size.width = 32 ∨ size.width = 64) ∧
    size.elements * size.width = size.data ∧ size.data ≤ 128 ∧
    (size.elements = 1 ↔ scalar = true) := by
  cases half <;> cases scalar <;> cases sz <;> cases q <;>
    simp [sailSize] at h <;> subst size <;> decide

theorem safe (shape : Shape) (f : Fields) (rd rn : RegNo) (a : Args)
    (h : emitted shape f rd rn = some a) :
    0 < a.size.width ∧ a.size.elements * a.size.width = a.size.data ∧
    a.size.data ≤ 128 ∧ a.dest ≤ 31 ∧ a.source ≤ 31 ∧
    (a.size.elements = 1 ↔ shape.scalar = true) := by
  rw [decode,sail,Option.map_eq_some_iff] at h
  obtain ⟨size,eq,rfl⟩ := h
  obtain ⟨legal,d,fit,scalar⟩ := geometry _ _ _ _ size eq
  exact ⟨show 0 < size.width by omega,d,fit,(registers _).2,(registers _).2,scalar⟩

theorem throughLoop {σ : Type} (shape : Shape) (f : Fields) (rd rn : RegNo) (a : Args)
    (h : emitted shape f rd rn = some a) (op : Convert a.size.width σ)
    (file : Nat → BitVec 128) (s : σ) (merge : Bool) :
    let src := file a.source
    let prior := file a.dest
    let width := a.size.width
    let n := a.size.elements
    sail shape f rd rn = some a ∧
    (packed op (src.setWidth a.size.data) ((n:Int)-1) (n+1) 0 (initial n merge prior) s).map
      (view width) =
    some (foreachLane op (lane width src) (List.range' 0 n) (start n merge (lane width prior)) s) := by
  obtain ⟨p,d,fit,_⟩ := safe shape f rd rn a h
  refine ⟨(decode shape f rd rn).symm.trans h,?_⟩
  rw [← d]
  exact packedAgreement op _ _ s _ merge p (d.symm ▸ fit)

#print axioms sizes
#print axioms modes
#print axioms registers
#print axioms decode
#print axioms undefined
#print axioms geometry
#print axioms safe
#print axioms throughLoop
end NiuePay.ConcreteVectorDecode
