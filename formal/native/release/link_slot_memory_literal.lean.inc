import ControlBounds
import LinkSlotMemory

namespace LiteralWrite
open Norito.Native.Flow Norito.Release.Bounds Norito.Release.LinkSlotMemory

abbrev W := BitVec 64
abbrev Mem := W → BitVec 8
inductive Region where | output | first | second
structure Event where
  pc : Nat
  region : Region
  addr : W
  size : W

def loan (out cap a b : W) : Region → W × W
  | .output => (out,cap)
  | .first => (a,2)
  | .second => (b,2)

def fits (out cap a b : W) (e : Event) : Prop :=
  let (base,size) := loan out cap a b e.region
  base.toNat ≤ e.addr.toNat ∧ e.addr.toNat + e.size.toNat ≤ base.toNat + size.toNat ∧
    base.toNat + size.toNat < 2^64

/-- Each store or returning memcpy can change every byte of its destination. -/
inductive Effects : List Event → Mem → Mem → Prop where
  | done (m) : Effects [] m m
  | step (effect : ∀ p : W, p.toNat < e.addr.toNat ∨ e.addr.toNat + e.size.toNat ≤ p.toNat → mid p = m p)
      (rest : Effects es mid last) : Effects (e::es) m last

theorem preserves {events out cap a b before after} (trace : Effects events before after)
    (bounds : ∀ e ∈ events, fits out cap a b e) (p : W)
    (separate : ∀ r, p.toNat < (loan out cap a b r).1.toNat ∨
      (loan out cap a b r).1.toNat + (loan out cap a b r).2.toNat ≤ p.toNat) : after p = before p := by
  induction trace with
  | done => rfl
  | @step _ _ es _ e eff _ ih =>
    have h := bounds e (by simp)
    have d := separate e.region
    rw [ih (fun x hx => bounds x (by simp [hx]))]; apply eff
    unfold fits at h
    cases hr : loan out cap a b e.region with
    | mk base size => rw [hr] at h d; simp at h d; omega

/-- Decode every visited store and call, collecting every indirect store and Darwin copy site.
    RET must consume the entire supplied sequence of actual branch decisions. -/
def sites (env : Env) (start : Nat) (code : Array Nat) :
    Nat → Nat → List (Nat × Bool) → Option (List Nat)
  | 0, _, _ => none
  | fuel+1, pc, guards => do
    guard (start ≤ pc && (pc-start)%4 == 0)
    let word ← code[(pc-start)/4]?
    let store ← decodeWrite word
    let record := match store with
      | .immediate rn _ _ | .indexed rn _ _ => rn != 31 && rn != 29
      | .none => false
    let op ← decode env false start (start+4*code.size) pc word
    if op == .ret then
      guard (guards.isEmpty && !record)
      return []
    let (next,tail) ← match op with
      | .abort | .ret => none
      | .go q | .call _ q => some (q,guards)
      | .choose fall taken => do
        let (site,pick)::more := guards | none
        guard (pc == site)
        some (if pick then taken else fall,more)
    let later ← sites env start code fuel next tail
    let extCopy ← if word >>> 26 == 37 then do
      let dst ← target pc (word%2^26) 26
      pure (env.imports.contains dst)
    else pure false
    return if record || extCopy then pc :: later else later

theorem toNatRoom (out cap tag body : W) (ho : out ≤ 0xffffffffffffffff-cap)
    (hc : 6 ≤ cap) (ht : tag ≤ cap-6) (hb : body ≤ cap-6-tag) :
    out.toNat+cap.toNat < 2^64 ∧ tag.toNat+body.toNat+6 ≤ cap.toNat := by
  have cm := cap.isLt
  have bound : cap ≤ (0xffffffffffffffff : W) := by change cap.toNat ≤ 18446744073709551615; omega
  change out.toNat ≤ (_-cap).toNat at ho
  change 6 ≤ cap.toNat at hc
  change tag.toNat ≤ (cap-6).toNat at ht
  change body.toNat ≤ (cap-6-tag).toNat at hb
  rw [BitVec.toNat_sub_of_le (by exact ht),BitVec.toNat_sub_of_le (by exact hc)] at hb
  rw [BitVec.toNat_sub_of_le (by exact hc)] at ht
  rw [BitVec.toNat_sub_of_le bound] at ho
  change out.toNat ≤ 18446744073709551615-cap.toNat at ho
  change tag.toNat ≤ cap.toNat-6 at ht
  change body.toNat ≤ cap.toNat-6-tag.toNat at hb
  omega

end LiteralWrite
