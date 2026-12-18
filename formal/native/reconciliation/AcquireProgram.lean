import AcquireSuccess

/-!
Derive the initial headers before entering the previous million-row
proof. The success trace reports the original eight pointers, and the
allocation failure path cannot enter the retail loop.
-/
namespace NiuePay.A64.Deferred.Capture.Projection.Acquire
open NiuePay.Batch ColumnMemory DescriptorMemory
set_option maxRecDepth 12288
set_option maxHeartbeats 1800000
set_option format.width 200

open Bridge (Environment Delivered)
open Lifetime (Primitive External timed)

-- Continue only from the success edge. In particular, the caller must
-- not feed an allocation error to the batch loop as a vector header.
def program (x : Regs) (a : Memory) (e : Environment) (b : Bases) (effect : Effects)
    (g : Generator.State) (slot : Refill.Slot) (f : Primitive) : Option Lifetime.Outcome := do
  let (z,_) ← reserve x e.slide a b effect f
  let edge ← Bridge.Edges.reserve z.mem (z.regs 31)
  if edge = 25 then timed x z.mem e g slot f else none

variable {x : Regs} {b : Bases} {effect : Effects} {e : Environment} {f : Primitive}
attribute [local irreducible] reserve Lifetime.timed Bridge.Edges.reserve

theorem decline (r : Room x) (pres : Preserves x effect) {k : Nat}
    (pos : 0 < requested x) (hk : k < 8) (h : Contract x (requested x) k b)
    (zero : b k = 0) (aligned : e.slide.toNat % 4096 = 0)
    (free : External f (home x) ((List.range k).map b)) (a : Memory)
    (g : Generator.State) (slot : Refill.Slot) :
    program x a e b effect g slot f = none := by
  obtain ⟨z,done,_,_,_,_,edge,_⟩ := refused r pres pos hk h zero aligned free a
  rw [program,done]
  simp only [Option.bind_eq_bind,Option.bind_some,edge]
  rfl

theorem occupied {n : Nat} {m : Memory} (pos : 0 < n) (b : Bases) :
    Lifetime.owned (vectors n 8 b m) (pointers b 8) = (List.range 8).map b := by
  rw [Lifetime.full,addresses]
  intro i hi
  change 0 < if i < 8 then n else 0
  rw [if_pos hi]
  exact pos

theorem retail (r : Room x) (pres : Preserves x effect)
    (h : Contract x 65535 8 b) (a : Memory) (aligned : e.slide.toNat % 4096 = 0)
    (free : External f (Bridge.Init.sp x) ((List.range 8).map b))
    (g : Generator.State) (slot : Refill.Slot) (seed : x 0 = Retail.seed)
    (length : (x 1).toNat = 1000000) (out : RecordMemory.Valid (x 8))
    (apart : (Region.mk (Bridge.Init.sp x) 768).separate (totalsArea (x 8)))
    (i : Generator.Inputs) :
    ∃ t z, Generator.totals i = some t ∧
      program x a e b effect g slot f = some (⟨t,1000000,0⟩,(List.range 8).map b,some z) ∧
      ((List.range 8).map b).Nodup ∧ Delivered x z t := by
  have n : requested x = 65535 := by rw [requested,length]; rfl
  have k : count x = 8 := by rw [count,n]; rfl
  have full : Contract x (requested x) (count x) b := by rw [n,k]; exact h
  obtain ⟨v,done,_,_,edge,ok⟩ := ready r pres full e.slide a f
  rw [n,k] at ok
  have ext : External f (Bridge.Init.sp x) (Lifetime.owned (vectors 65535 8 b v.mem)
      (pointers b 8)) := by rw [occupied (by decide : 0 < 65535)]; exact free
  obtain ⟨t,z,valid,finished,once,delivered⟩ :=
    Lifetime.million ok ext aligned g slot seed length out apart i
  rw [addresses] at finished once
  refine ⟨t,z,valid,?_,once,delivered⟩
  rw [program,done]
  simp only [Option.bind_eq_bind,Option.bind_some,edge,if_true]
  exact finished

#print axioms decline
#print axioms occupied
#print axioms retail
end NiuePay.A64.Deferred.Capture.Projection.Acquire
