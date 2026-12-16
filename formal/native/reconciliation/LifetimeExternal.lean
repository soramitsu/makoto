import LifetimeMemory

/-!
A witness for the external-call contract. Every unprotected register
changes, including X30. Every byte outside the active stack interval
changes its definedness. The call trace records storage lifetimes.
This adversarial model deliberately forgets even unrelated heap data.
It neither models ownership in the allocator nor verifies libSystem.
-/
namespace NiuePay.A64.Deferred.Capture.Projection.Lifetime
open NiuePay.Batch ColumnMemory
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option format.width 200

private def alter : Option Byte → Option Byte
  | some _ => none
  | none => some 0

/-- The return PC uses the incoming link. The protected interval starts
at the deallocator's own entry SP, after any destructor frame pop. -/
def clobber (sp : Word) : Primitive := fun u =>
  let regs := fun i => if 19 ≤ i ∧ i ≤ 29 ∨ i = 31 then u.x i else u.x i + 1
  let mem := fun q : Word =>
    if (u.x 31).toNat ≤ q.toNat ∧ q.toNat < sp.toNat + 768 then u.mem q else alter (u.mem q)
  ⟨⟨regs,mem⟩,u.x 30⟩

variable {v : Vectors} {b : Bases} {sp : Word} {u : CPU}

private theorem changed (w : Word) : w + 1 ≠ w := by
  intro eq
  have zero := congrArg (fun x => x - w) eq
  dsimp only at zero
  rw [BitVec.add_comm,BitVec.add_sub_cancel,BitVec.sub_self] at zero
  contradiction

theorem registers (sp : Word) (u : CPU) (i : Nat) :
    (clobber sp u).cpu.x i = u.x i ↔ 19 ≤ i ∧ i ≤ 29 ∨ i = 31 := by
  dsimp only [clobber]
  split
  · exact iff_of_true rfl (by assumption)
  · exact iff_of_false (changed _) (by assumption)

theorem pc (sp : Word) (u : CPU) :
    (clobber sp u).pc = u.x 30 ∧ (clobber sp u).cpu.x 30 ≠ (clobber sp u).pc := by
  exact ⟨rfl,fun eq => (by decide : ¬(19 ≤ 30 ∧ 30 ≤ 29 ∨ 30 = (31 : Nat)))
    ((registers sp u 30).mp eq)⟩

theorem memory (sp : Word) (u : CPU) (q : Word) :
    (clobber sp u).cpu.mem q = u.mem q ↔ (u.x 31).toNat ≤ q.toNat ∧ q.toNat < sp.toNat + 768 := by
  have diff : alter (u.mem q) ≠ u.mem q := by cases u.mem q <;> simp [alter]
  dsimp only [clobber]
  split
  · exact iff_of_true rfl (by assumption)
  · exact iff_of_false diff (by assumption)

theorem effect (sp : Word) (u : CPU) : Effect sp u (clobber sp u) :=
  ⟨(pc sp u).1,fun i keep => (registers sp u i).mpr keep,
   fun q lo hi => (memory sp u q).mpr ⟨lo,hi⟩⟩

theorem adversary (sp : Word) (nonnull : ∀ i, i < 8 → (v i).cap ≠ 0 → b i ≠ 0) :
    External (clobber sp) sp (owned v b) := by
  refine ⟨?_,fun t _ _ _ => effect sp t⟩
  intro p hp
  obtain ⟨i,hi,live,rfl⟩ := (owner p).mp hp
  exact nonnull i hi live

theorem possible (sp : Word) :
    (∃ f, External f sp (owned v b)) ↔ ∀ i, i < 8 → (v i).cap ≠ 0 → b i ≠ 0 := by
  constructor
  · rintro ⟨f,h⟩ i hi live
    exact h.nonnull (b i) ((owner (b i)).mpr ⟨i,hi,live,rfl⟩)
  · exact fun nonnull => ⟨_,adversary sp nonnull⟩

/-- The final transfer invalidates all four saved words. Earlier
calls keep all of them, including the highest byte of LR. -/
theorem frame (room : 32 ≤ sp.toNat) (entry : u.x 31 = sp - 32 ∨ u.x 31 = sp)
    (k : Nat) (hk : k < 32) :
    let q := offset (sp - 32) k
    (clobber sp u).cpu.mem q = u.mem q ↔ u.x 31 = sp - 32 := by
  have sub : (sp - 32).toNat = sp.toNat - 32 :=
    BitVec.toNat_sub_of_le (BitVec.le_def.mpr room)
  dsimp only
  rw [memory,Stack.position room hk]
  constructor
  · intro bounds
    rcases entry with h|h
    · exact h
    · rw [h] at bounds
      omega
  · intro h
    rw [h]
    omega

/-- No payload bytes, even in spare capacity, are protected. -/
theorem payload (layout : Bridge.Layout sp v b) (entry : u.x 31 = sp - 32 ∨ u.x 31 = sp)
    {c : Nat} (hc : c < 8) {q : Word} (hit : (allocation v b c).contains q) :
    (clobber sp u).cpu.mem q ≠ u.mem q := by
  have sub : (sp - 32).toNat = sp.toNat - 32 :=
    BitVec.toNat_sub_of_le (BitVec.le_def.mpr (Nat.le_trans (by decide) layout.room))
  have room := layout.room
  have lo : (b c).toNat ≤ q.toNat := hit.1
  have hi := hit.2
  have sep := layout.away c hc
  rw [Ne,memory]
  rcases entry with h|h <;> rw [h] <;> omega

#print axioms registers
#print axioms pc
#print axioms memory
#print axioms effect
#print axioms adversary
#print axioms possible
#print axioms frame
#print axioms payload
end NiuePay.A64.Deferred.Capture.Projection.Lifetime
