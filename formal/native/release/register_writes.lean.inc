import LinkRegister

namespace Norito.Release.RegisterWrites
open Norito.Native.Flow Norito.Release.LinkRegister

/-- Conservative destinations in the integer register file. The ordinary memory
    classes include the base even when the addressing mode has no writeback.
    W-register writes and X-register writes name the same integer register. -/
def destinations (w : Nat) : Option (List Nat) := do
  let rd := bits w 0 5
  let rn := bits w 5 5
  let g := bits w 25 4
  if w == 0xd63f0200 || w >>> 26 == 37 then return [30]
  if w == 0xd65f03c0 || w >>> 26 == 5 || w &&& 0xff000010 == 0x54000000 ||
      w &&& 0x7e000000 == 0x34000000 || w &&& 0x7e000000 == 0x36000000 then return []
  if w &&& 0x3a000000 == 0x28000000 then
    let loaded := bits w 22 1 == 1 && bits w 26 1 == 0
    let updated := bits w 23 1 == 1
    return (if updated then [rn] else []) ++ (if loaded then [rd,bits w 10 5] else [])
  if w &&& 0xffe0fc00 == 0x4d40cc00 then return [rn]
  if [4,6,12,14].contains g then
    let cls := w &&& 0x3b000000
    guard (cls == 0x38000000 || cls == 0x39000000 || cls == 0x18000000)
    return if bits w 26 1 == 1 then [rn] else [rd,rn]
  guard ([5,7,8,9,13,15].contains g)
  -- SIMD EOR and PMULL write only the vector register bank.
  if w &&& 0xffe0fc00 == 0x6e201c00 || w &&& 0xffe0fc00 == 0x0ee0e000 then return []
  return [rd]

def applyWrites (r : Nat → W) : List (Nat × W) → Nat → W
  | [] => r
  | (d,val) :: more => applyWrites (fun i => if i = d then val else r i) more

theorem unmodified (writes : List (Nat × W)) (allowed : List Nat) (r : Nat → W)
    (declared : ∀ pair ∈ writes, pair.1 ∈ allowed) (preserved : reg ∉ allowed) :
    applyWrites r writes reg = r reg := by
  induction writes generalizing r with
  | nil => rfl
  | cons pair rest ih =>
    obtain ⟨d,val⟩ := pair
    have tail := fun pair (h : pair ∈ rest) => declared pair (List.mem_cons_of_mem _ h)
    have ne : reg ≠ d := fun h => preserved (h ▸ declared (d,val) (by simp))
    simp only [applyWrites,ih _ tail,ne,if_false]

def ordinary (w depth : Nat) : Bool :=
  match decode w depth, destinations w with
  | some .keep, some ds => !ds.contains 30
  | some .keep, none | none, _ => false
  | _, _ => true

/-- Every allowed update may put an arbitrary word into its destination.
    The incoming link follows from the destination check at this fetched PC. -/
theorem ordinaryTransition {w d : Nat} (ok : ordinary w d = true)
    (keep : decode w d = some .keep) (ds : destinations w = some outputs)
    (writes : List (Nat × W)) (regs : Nat → W) (declared : ∀ p ∈ writes, p.1 ∈ outputs)
    (word : (pc,w) ∈ f.code)
    (flow : eval env f.start f.finish w ⟨pc,d⟩ = some es) (edge : e ∈ es)
    (privateBytes : (labels pc).slot = true → nextSlot = slot) :
    Transition env f labels ⟨pc,d⟩ ⟨regs 30,slot⟩ e ⟨applyWrites regs writes 30,nextSlot⟩ := by
  have safe : 30 ∉ outputs := by simpa [ordinary,keep,ds] using ok
  exact .exec (afterCall := 0) word keep flow edge (unmodified writes outputs regs declared safe) privateBytes

end Norito.Release.RegisterWrites
