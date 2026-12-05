namespace Norito.Release.FinalGuard

abbrev Memory := Int → UInt8

inductive Object where
  | stack | result
  deriving DecidableEq

structure Window where
  object : Object
  offset : Int
  size : Nat
  deriving DecidableEq

def safe (depth size : Nat) (slot : Int) (w : Window) : Bool :=
  match w.object with
  | .stack => -(depth : Int) ≤ w.offset && w.offset + w.size ≤ 0 &&
    (w.size == 0 || w.offset + w.size ≤ slot || slot + 8 ≤ w.offset)
  | .result => 0 ≤ w.offset && w.offset + w.size ≤ size

def address (top result : Int) (w : Window) :=
  (if w.object = .stack then top else result) + w.offset

-- Every effect may change arbitrary bytes in its permitted range. A transitively
-- called routine may also write anywhere below the caller's allocated frame.
inductive Trace (top result : Int) (depth : Nat) (ws : List Window) : Memory → Memory → Prop
  | stop (m) : Trace top result depth ws m m
  | step {w m n k} (member : w ∈ ws)
      (footprint : ∀ p, top-depth ≤ p →
        ¬ (address top result w ≤ p ∧ p < address top result w + w.size) → n p = m p)
      (tail : Trace top result depth ws n k) : Trace top result depth ws m k

theorem intact {top result slot : Int} {depth size : Nat} {windows : List Window}
    (live : -(depth : Int) ≤ slot ∧ slot+8 ≤ 0)
    (separate : result+size ≤ top-depth ∨ top ≤ result)
    (validated : windows.all (safe depth size slot) = true)
    {before after : Memory} (trace : Trace top result depth windows before after) :
    ∀ j : Int, 0 ≤ j → j < 8 → after (top+slot+j) = before (top+slot+j) := by
  induction trace with
  | stop => simp
  | @step w m n k member footprint tail ih =>
    intro j lo hi
    rw [ih j lo hi]
    apply footprint _ (by omega)
    have valid := List.all_eq_true.mp validated w member
    cases w with
    | mk object off bytes =>
      cases object <;>
        simp only [safe, address, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
          beq_iff_eq, reduceCtorEq, if_false, if_true] at valid ⊢ <;> omega

-- Decode the whole length-mask, indexed marker store and conditional bzero
-- argument setup, including the one interleaved vector store in SHA-512.
def padBounds (ops : List Nat) : Option (Nat × Nat) := do
  let (mask, base, rest) ← match ops with
    | 0x92401695 :: b :: xs => some (63, b, xs)
    | 0x92401ad7 :: b :: 0xad0307e0 :: xs => some (127, b, xs)
    | _ => none
  guard (base &&& 0xffc003ff == 0x910003e8)
  let r := if mask = 63 then 21 else 23
  let k := if mask = 63 then 6 else 7
  guard (rest == [0x8b000108 + r*65536,0x52801009,0x39000109,
    0xf100001f + mask*1024 + r*32,0x540000c0,0x91000500,0xd2400001 + (k-1)*1024 + r*32])
  return (mask, (base >>> 10)%4096)

def paddingSafe (depth : Nat) (slot : Int) (mask block : Nat) (residue : Fin (mask+1)) :=
  let marker : Int := -(depth : Int)+block+residue.val
  safe depth 0 slot ⟨.stack,marker,1⟩ &&
  (residue.val == mask ||
    (safe depth 0 slot ⟨.stack,marker+1,residue.val ^^^ mask⟩ &&
     marker+1+(residue.val ^^^ mask : Nat) == -(depth : Int)+block+mask+1))

end Norito.Release.FinalGuard
