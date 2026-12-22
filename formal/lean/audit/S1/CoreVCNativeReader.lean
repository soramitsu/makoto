import CoreVCNativeBytes

/-! Read canonical Core directly from the packet. The decoder must consume
the last byte. Exact re-encoding is still checked independently. -/
namespace Makoto.S1.CoreVC.Native.Verify
open Bridge NativeProof EvidenceReplay Windows
set_option autoImplicit false
set_option maxHeartbeats 3000000

def parse (depth : Nat) (core : List UInt8) : Option CoreJson.J := do
  let (tree,[]) ← CoreJson.read depth (core.map fun b => Char.ofNat b.toNat) | none
  return tree

def check (kernel : DirectAffineGoal.Kernel) (mode : Mode) (budget depth : Nat)
    (packet : Packet) (plans : List Plan) : Bool :=
  match parse depth packet.core with
  | none => false
  | some tree => accepts kernel mode budget packet ⟨depth,tree,plans⟩

variable {k : DirectAffineGoal.Kernel} {m : Mode} {n d : Nat}
  {x : Packet} {plans : List Plan}

theorem check_iff : check k m n d x plans = true ↔
    ∃ tree, parse d x.core = some tree ∧ accepts k m n x ⟨d,tree,plans⟩ = true := by
  cases seen : parse d x.core <;> simp [check,seen]

/-- For each accepted packet, the Core octets identify exactly one program.
All its regenerated goals hold under their original premises. The per-mode
execution conclusion ranges over the entire eligible function table. -/
theorem checked (ok : check k m n d x plans = true) :
    ∃ p gs, (∀ q, CoreBytes.Projected (packBytes x.core) Schema.decode q ↔ q = p) ∧
      m.goals p n = some gs ∧ x.rules = 2 ∧ x.statements = gs.map Goal.lines ∧
      gs.length = x.receipts.length ∧ Valid gs ∧ m.Checked p n := by
  obtain ⟨_,_,accepted⟩ := check_iff.mp ok
  exact from_octets accepted

theorem execution (ok : check k m n d x plans = true)
    {p : Schema.Program} (read : CoreBytes.Projected (packBytes x.core) Schema.decode p) :
    m.Checked p n := by
  obtain ⟨_,_,accepted⟩ := check_iff.mp ok
  exact (sound accepted).2 p read

theorem repeated (bad : ¬ (x.receipts.map Receipt.bytes).Nodup) : check k m n d x plans = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  obtain ⟨_,_,accepted⟩ := check_iff.mp ok
  obtain ⟨_,_,_,_,_,_,_,_,_,distinct,_⟩ := inventory accepted
  exact bad distinct

theorem wrong_size (bad : x.receipts.length ≠ plans.length) : check k m n d x plans = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  obtain ⟨tree,_,accepted⟩ := check_iff.mp ok
  exact Bool.false_ne_true ((insufficient (w := ⟨d,tree,plans⟩)
    (k := k) (m := m) (n := n) (x := x) bad).symm.trans accepted)

theorem controls :
    (parse 4 [123,125]).isSome = true ∧ parse 0 [123,125] = none ∧
    parse 4 [123,125,0] = none ∧ parse 4 [123,125,32] = none ∧
    parse 4 [123,34,120,34,58,48,44,34,120,34,58,49,125] = none ∧
    parse 4 [123,34,120,34,58,48,49,125] = none ∧
    parse 4 [34,255,34] = none := by
  change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

#print axioms check_iff
#print axioms checked
#print axioms execution
#print axioms repeated
#print axioms wrong_size
#print axioms controls

end Makoto.S1.CoreVC.Native.Verify
