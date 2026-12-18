import AcquireEntry
import AcquireAttempt

/-!
A stopped computation returns unchanged without making another
request. For positive inputs only successful transitions advance the
acquired prefix. Zero skips the first five requests and tests the last
three fresh length/capacity pairs.
-/
namespace NiuePay.A64.Deferred.Capture.Projection.Acquire
open NiuePay.Batch ColumnMemory DescriptorMemory
set_option maxRecDepth 12288
set_option maxHeartbeats 1800000
set_option format.width 200

abbrev Error := Nat × Word × Word
abbrev Delivery := Memory × Option Error

def advance (x : Regs) (slide : Word) (b : Bases) (effect : Effects)
    (n k : Nat) (prev : Option Delivery) : Option Delivery := do
  let (m,stop) ← prev
  match stop with
  | some reason => return (m,some reason)
  | none =>
    let (z,o) ← attempt x slide b effect n k m
    return (z,o.map (fun e => (k,e)))

def loop (x : Regs) (slide : Word) (a : Memory) (b : Bases) (effect : Effects)
    (n : Nat) : Nat → Option Delivery
  | 0 => (beginAt x slide a).map (fun m => (m,none))
  | k+1 => advance x slide b effect n k (loop x slide a b effect n k)

def emptyChecks (m : Memory) (p : Word) : Option Unit := do
  for i in [5,6,7] do
    let len ← read64 m (offset p (24*i+16))
    let size ← read64 m (offset p (24*i))
    if ¬ (0 : Word) ≤ size - len then failure
  return ()

def scratch (x : Regs) (slide : Word) (a : Memory) (b : Bases) (effect : Effects) : Option Delivery :=
  if prepare x = 0 then do
    let m ← beginAt x slide a
    let _ ← emptyChecks m (cells x)
    return (m,none)
  else loop x slide a b effect (requested x) 8

variable {x : Regs} {slide : Word} {b : Bases} {effect : Effects} {a m : Memory}
  {n k : Nat}

theorem emptyRead {p : Word} (h : Grid m p 0 0 b) : emptyChecks m p = some () := by
  obtain ⟨a5,b5,_⟩ := zeroLength h (by decide : 5 < 8)
  obtain ⟨a6,b6,_⟩ := zeroLength h (by decide : 6 < 8)
  obtain ⟨a7,b7,_⟩ := zeroLength h (by decide : 7 < 8)
  unfold emptyChecks
  simp only [List.forIn_cons,List.forIn_nil,a5,b5,a6,b6,a7,b7,Option.bind_eq_bind,Option.bind_some]
  rfl

theorem splitAt (x : Regs) :
    prepare x = 0 ↔ requested x = 0 := by
  rw [capped]
  have small : requested x < 2^64 := Nat.lt_of_le_of_lt (limit x) (by decide)
  constructor
  · intro eq
    have v := congrArg BitVec.toNat eq
    change (BitVec.ofNat 64 (requested x)).toNat = 0 at v
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt small] at v
    exact v
  · intro eq
    rw [eq]
    rfl

theorem succeeded (r : Room x) (pres : Preserves x effect)
    (pos : 0 < n) (bound : n ≤ 65535) (hk : k < 8) (ok : b k ≠ 0)
    (live : Grid m (cells x) n k b) (slide : Word) :
    ∃ z, advance x slide b effect n k (some (m,none)) = some (z,none) ∧
      Grid z (cells x) n (k+1) b ∧ Frame x m z := by
  obtain ⟨g,f⟩ := retained r live pres hk (0,b k,request n k)
  have h := g.next r.header.2.1 hk (b k)
  have self : insert b k (b k) = b := by
    funext i
    by_cases e : i = k <;> simp [insert,e]
  rw [self] at h
  refine ⟨_,?_,h,f.then (Frame.commit r _ hk _ _)⟩
  have run := evaluated r live pos bound hk slide effect
  dsimp only at run
  rw [if_neg ok,if_neg ok] at run
  rw [advance]
  simp only [Option.bind_eq_bind,Option.bind_some,run]
  rfl

theorem successPrefix (r : Room x) (pres : Preserves x effect)
    (pos : 0 < n) (bound : n ≤ 65535) (hk : k ≤ 8) (ok : ∀ i, i < k → b i ≠ 0)
    (slide : Word) (a : Memory) :
    ∃ m, loop x slide a b effect n k = some (m,none) ∧
      Grid m (cells x) n k b ∧ Frame x (base x slide a) m := by
  induction k with
  | zero =>
    obtain ⟨z,run,live,held⟩ := begun r slide a n b
    exact ⟨_,by rw [loop,run]; rfl,live,held⟩
  | succ k ih =>
    obtain ⟨m,run,live,held⟩ := ih (by omega) (fun i hi => ok i (by omega))
    obtain ⟨z,next,h,f⟩ := succeeded r pres pos bound (by omega) (ok k (by omega)) live slide
    exact ⟨z,by rw [loop,run,next],h,held.then f⟩

#print axioms emptyRead
#print axioms splitAt
#print axioms succeeded
#print axioms successPrefix
end NiuePay.A64.Deferred.Capture.Projection.Acquire
