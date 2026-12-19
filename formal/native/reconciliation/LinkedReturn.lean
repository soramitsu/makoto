import LinkedResult

/-! Carry the saved closure registers through each possible terminal call.
The last five words reload the caller's registers, add back the frame
size, and return to the recovered LR. -/
namespace NiuePay.A64.Residual.Transfer
open NiuePay.Batch Bytes Stores Driver
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

def savedReg : Nat → Nat
  | 0 => 22
  | 1 => 21
  | 2 => 20
  | 3 => 19
  | 4 => 29
  | _ => 30

abbrev Regs := Nat → Word

def Saved (m : Memory) (base : Word) (x : Regs) :=
  ∀ i, i < 6 → Arguments.AtWord m base (16+i) (x (savedReg i))

variable {base dest : Word} {x : Regs} {m after : Memory} {s : Totals}
    {data : Data} {supply : Supply} {b : Bases}

theorem saved (before : Saved m base x) (room : base.toNat + 176 ≤ 2^64)
    (sep : Separate dest (base.toNat + 128) 48) (framed : Framed dest m after) :
    Saved after base x := by
  intro i hi k hk
  have addr : (Stores.address base (16+i) k).toNat = base.toNat + 8*(16+i)+k := by
    unfold Stores.address slotAddress
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show 8*(16+i) < 2^64 by omega),
      Nat.mod_eq_of_lt (show base.toNat + 8*(16+i) < 2^64 by omega),
      Nat.mod_eq_of_lt (show k < 2^64 by omega), Nat.mod_eq_of_lt (by omega)]
  rw [framed, before i hi k hk]
  unfold outside
  unfold Separate at sep
  omega

private theorem spill {part : Chain.Part} (initial : RecordAt m base s)
    (ready : Chain.Ready base part) (before : Saved part.mem base x)
    (room : base.toNat + 176 ≤ 2^64) :
    ∃ out next, Publication.invoke (Chain.prepare base m part.mem) part.x part.sp =
        some (out, next) ∧ RecordAt next base out.totals ∧ Saved next base x := by
  obtain ⟨opening, frame⟩ := Chain.carry initial part.mem
  have abi : Arguments.Convention (Chain.prepare base m part.mem) part.x part.sp part.last part.args :=
    Arguments.stable ready.abi (by rw [ready.ledger]; exact frame)
      (Stores.stack part.sp ready.stack frame)
  have layout : Layout (Chain.prepare base m part.mem) (part.x 0) part.sp s
      part.args.bases part.args.lengths part.data := by
    rw [ready.ledger]
    exact ⟨opening, fun _ => stableColumns ready.backing ready.columns frame,
      fun _ => ready.columns, ready.stack⟩
  obtain ⟨result, call, _, _, pub, _⟩ := Publication.linked abi layout
  rw [ready.ledger] at pub
  refine ⟨result.out, result.after, ?_, pub.bytes, ?_⟩
  · rw [Publication.invoke, call]
    rfl
  · apply saved before room (dest := base) (Or.inl (by omega))
    exact fun q h => (pub.other q h).trans (frame q h)

-- Any nonempty prefix of the million-row chain ends with a call whose
-- supplied save area was protected by the ledger writeback theorem.
theorem preserved {p : Fetch.Program} {e : Driver.Exit}
    (initial : RecordAt m base s) (room : base.toNat + 176 ≤ 2^64)
    (prepared : ∀ i, i < 16 → Prepared base 1000000 b data (blockStart i) (blockEnd i)
      (supply (blockStart i) (blockEnd i)))
    (frames : ∀ i, i < 16 → Saved (supply (blockStart i) (blockEnd i)).mem base x)
    (ran : drive (Fetch.invoke p) .timed (window supply data) base 65535 1000000 16 0 m =
      some (e, after)) : Saved after base x := by
  rw [Fetch.same] at ran
  suffices ∀ (fuel i : Nat) (mem : Memory) (t : Totals), i < 16 → RecordAt mem base t →
      drive Publication.invoke .timed (window supply data) base 65535 1000000 fuel
        (blockStart i) mem = some (e,after) → Saved after base x from
    this 16 0 m s (by decide) initial ran
  intro fuel
  induction fuel with
  | zero =>
    intro i mem t index _ h
    have active : blockStart i < 1000000 := by
      rw [BitVec.lt_def, (schedule i index).1]
      change _ < 1000000
      omega
    rw [drive, if_pos active] at h
    contradiction
  | succ fuel ih =>
    intro i mem t index stored h
    obtain ⟨lo, hi, _, _, more, last⟩ := schedule i index
    have active : blockStart i < 1000000 := by
      rw [BitVec.lt_def, lo]
      change _ < 1000000
      omega
    have bound : (blockEnd i).toNat ≤ (1000000 : Word).toNat := by
      change _ ≤ 1000000
      omega
    have view := projected (prepared i index) (by omega) bound (by omega)
    obtain ⟨out,next,call,ledger,kept⟩ := spill stored view.ready (frames i index) room
    rw [drive, if_pos active] at h
    unfold blockEnd at call
    simp only [call, Option.bind_eq_bind, Option.bind_some, Option.pure_def, true_and] at h
    split at h
    · cases h
      exact kept
    split at h
    · cases h
    by_cases later : i < 15
    · rw [← show blockEnd i = upper .timed 65535 1000000 (blockStart i) from rfl,
          (more later).1] at h
      exact ih (i+1) next out.totals (by omega) ledger h
    · have eq : i = 15 := by omega
      have done := (last eq).2.1
      unfold blockEnd at done
      rw [done] at h
      cases fuel <;> rw [drive, if_neg (by decide)] at h <;> cases h <;> exact kept

structure Return where
  x : Bank
  sp : Word
  pc : Word

def finish (m : Memory) (base : Word) :=
  loads (readWord m base) (fun x => do
    let add ← Mach.closureWords[276]?
    let ret ← Mach.closureWords[277]?
    guard (add &&& 0xffc003ff = 0x910003ff ∧ ret = 0xd65f03c0)
    let pc ← x 30
    return (⟨x,base + BitVec.ofNat 64 (add / 1024 % 4096),pc⟩ : Return))
    ((Mach.closureWords.drop 273).take 3) (fun _ => none)

theorem restore (ready : Saved m base x) :
    ∃ r, finish m base = some r ∧ r.sp = base + 176 ∧ r.pc = x 30 ∧
      ∀ i, i < 6 → r.x (savedReg i) = some (x (savedReg i)) := by
  have rd (j : Nat) (hj : j < 6) :
      readWord m base (16+j) = some (x (savedReg j)) :=
    littleEndian _ _ (ready j hj)
  have decode : finish m base = (do
      let a ← readWord m base 20
      let b ← readWord m base 21
      let c ← readWord m base 18
      let d ← readWord m base 19
      let e ← readWord m base 16
      let f ← readWord m base 17
      return ⟨put (put (put (put (put (put (fun _ => none) 29 a) 30 b) 20 c) 19 d) 22 e) 21 f,
              base + 176, b⟩) := by rfl
  rw [decode]
  have r0 := rd 0 (by decide)
  have r1 := rd 1 (by decide)
  have r2 := rd 2 (by decide)
  have r3 := rd 3 (by decide)
  have r4 := rd 4 (by decide)
  have r5 := rd 5 (by decide)
  simp only [Nat.reduceAdd] at r0 r1 r2 r3 r4 r5
  rw [r0,r1,r2,r3,r4,r5]
  simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  refine ⟨_, rfl, rfl, rfl, ?_⟩
  intro i h
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

#print axioms saved
#print axioms preserved
#print axioms restore
end NiuePay.A64.Residual.Transfer
