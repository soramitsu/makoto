namespace Norito.Release.ClosedSHA
open Norito.Native.Flow Norito.Native.ShaLoans Norito.Release.ShaEntry

/-- Child contracts are keyed by the caller PC as well as the destination. -/
inductive Completes (fetch : Nat → Option Norito.Release.ShaEntry.Event) (child : Nat → Nat → Nat → Prop)
    (phase : Nat → Nat → Prop) : Nat → Nat → Prop where
  | ret {p} (op : fetch p = some (.op .ret)) : Completes fetch child phase p 1
  | stop {p} (op : fetch p = some (.op .abort)) : Completes fetch child phase p 1
  | go {p t n} (op : fetch p = some (.op (.go t))) (tail : Completes fetch child phase t n) :
      Completes fetch child phase p (1+n)
  | choose {p t u n m} (op : fetch p = some (.op (.choose t u))) (left : Completes fetch child phase t n)
      (right : Completes fetch child phase u m) : Completes fetch child phase p (1+max n m)
  | call {p d t k n} (op : fetch p = some (.op (.call d t))) (body : child p d k)
      (tail : Completes fetch child phase t n) : Completes fetch child phase p (1+k+n)
  | bytes {p t k n} (op : fetch p = some (.bytes t)) (body : phase p k)
      (tail : Completes fetch child phase t n) : Completes fetch child phase p (k+n)

-- A progress event starts at MOV X20,#0. Only straight-line, X20-preserving
-- instructions and the final B +16 lead to the first byte (word 3 of `up`).
def preserves20 (w : Nat) : Bool :=
  !(w >>> 26 == 5 || w >>> 26 == 37 || w &&& 0xff000010 == 0x54000000) &&
  (Sha512FinalProgress.keeps w 20 ||
    w &&& 0xbf08fc00 == 0x0f00e400 || w &&& 0xffffffe0 == 0x6f00e400)

def setup (xs : List Nat) : Bool := xs.length ≥ 2 &&
  xs.head? == some 0xd2800014 && xs.getLast? == some 0x14000004 &&
  ((xs.drop 1).take (xs.length-2)).all preserves20

def CompressorLoan (env : Env) (f : Routine) (fetch : Nat → Nat) (pc dest sz : Nat) :=
  ∀ (top x29 : Int) (d : Nat), Reach env f ⟨pc,d⟩ x29 →
    0 ≤ top-d ∧ top < 2^64 → top%16 = 0 →
    ∃ s b, arguments pc (fetch (pc-8)) (fetch (pc-4)) (fetch pc) d dest (some x29) = some (s,b) ∧
      0 ≤ top+s ∧ top+s+sz ≤ top ∧ 0 ≤ top+b ∧ top+b+2*sz ≤ top ∧
      top+s+sz < 2^64 ∧ top+b+2*sz < 2^64 ∧
      (top+s+sz ≤ top+b ∨ top+b+2*sz ≤ top+s) ∧ (top+s)%8 = 0
end Norito.Release.ClosedSHA
