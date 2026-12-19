import LinkedAdapterChain
import LinkedExit

/-! Use the saved return address of the actual closure BL. Only the
ledger is replaced when chaining, so both saved words remain readable. -/
namespace NiuePay.A64.Residual.Adapter
open NiuePay.Batch Bytes Arguments Driver
open CallerInput.A64
open Fetch.AdapterExit
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

private theorem retained {base sp v : Word} {j : Nat} {m fresh : Memory}
    (fit : sp.toNat + 160 = base.toNat) (hj : j < 20) (old : AtWord fresh sp j v) :
    AtWord (Chain.prepare base m fresh) sp j v := by
  intro k hk
  rw [Chain.prepare, if_pos, old k hk]
  left
  unfold Stores.address Stores.slotAddress
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show 8*j < 2^64 by omega),
    Nat.mod_eq_of_lt (show sp.toNat + 8*j < 2^64 by omega),
    Nat.mod_eq_of_lt (show k < 2^64 by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem untouched (z : Regs) (j : Nat) (lo : 18 ≤ j) (hi : j ≤ 28) :
    Guard.ready z 1000000 j = z j := by
  have cases11 : j = 18 ∨ j = 19 ∨ j = 20 ∨ j = 21 ∨ j = 22 ∨ j = 23 ∨
      j = 24 ∨ j = 25 ∨ j = 26 ∨ j = 27 ∨ j = 28 := by omega
  rcases cases11 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem exitAt {x : Regs} {m current : Memory} {b : Bases} {data : Data} {s : Totals}
    (p : Fetch.Program) (layout : Layout m (x 31) (x 20) 1000000 b data)
    (initial : Stores.RecordAt current (x 31) s)
    (slide : Word) (vec scratch : Regs) (i : Nat) (index : i < 16) :
    let v := Driver.window (supply x m b data slide) data (blockStart i) (blockEnd i)
    let pre := Chain.prepare (x 31) current v.mem
    ∃ c result ret ctx cpu,
      selected (blockStart i) = some c ∧
      ClosureCalls.jump Mach.adapterWords AdapterCall.start slide 71 =
        some (slide + AdapterCall.batch, continuation slide) ∧
      Fetch.call p pre v.x v.sp = some result ∧
      Stores.Published pre (v.x 0) v.sp v.args.bases v.args.lengths v.data result ∧
      Callee (layoutAt v.x vec v.sp (continuation slide) v.last v.args.bases)
        (returned scratch v.x v.sp (continuation slide) result.out)
        v.sp (continuation slide) result.out ctx cpu ∧
      Fetch.AdapterExit.execute result.after (Mach.adapterWords.drop 72)
        (returned scratch v.x v.sp (continuation slide) result.out) = some ret ∧
      Restores (Guard.entered x c slide) result.out ret := by
  intro v pre
  obtain ⟨lo, hi, _⟩ := schedule i index
  have bound : (blockEnd i).toNat ≤ (1000000 : Word).toNat := by change _ ≤ 1000000; omega
  have ready : Chain.Ready (x 31) v :=
    (projected (preparedAt layout slide i index) (by omega) bound (by omega)).ready
  obtain ⟨before, frame⟩ := Chain.carry initial v.mem
  have abi : Convention pre v.x v.sp v.last v.args :=
    Arguments.stable ready.abi (by rw [ready.ledger]; exact frame)
      (Stores.stack v.sp ready.stack frame)
  have placed : Stores.Layout pre (v.x 0) v.sp s v.args.bases v.args.lengths v.data := by
    rw [ready.ledger]
    exact ⟨before, fun _ => Stores.stableColumns ready.backing ready.columns frame,
      fun _ => ready.columns, ready.stack⟩
  obtain ⟨c, picked, entry, _, actual⟩ := handoffAt layout slide i index
  let z := Guard.entered x c slide
  let y := Guard.ready z 1000000
  have f : Frame y := (setup layout entry).1
  have same : v.mem = (delivered y m b).mem := congrArg Chain.Part.mem actual
  have sp : v.sp = stack y := congrArg Chain.Part.sp actual
  have regs : v.x = registers (delivered y m b) (link slide) := congrArg Chain.Part.x actual
  have fit : v.sp.toNat + 160 = (x 31).toNat := by rw [sp]; exact f.fit
  have sep : Stores.Separate (v.x 0) v.sp.toNat 160 := by
    rw [ready.ledger]; exact Or.inr (Nat.le_of_eq fit)
  have saves := savedWords f m b
  have fp : AtWord pre v.sp 18 (z 29) := by
    apply retained fit (by decide)
    rw [same, sp]
    exact saves.1
  have lr : AtWord pre v.sp 19 (z 30) := by
    apply retained fit (by decide)
    rw [same, sp]
    exact saves.2
  have keep (j : Nat) (low : 18 ≤ j) (high : j ≤ 28) : v.x j = z j := by
    rw [regs]
    exact (kept y m b data (link slide) low high).trans (untouched z j low high)
  obtain ⟨r, ret, ctx, cpu, edge, ran, _, _, pub, _, actualRet, exit, restore⟩ :=
    linkedExit (caller := z) p slide vec scratch abi placed fit sep fp lr keep
  exact ⟨c, r, ret, ctx, cpu, picked, edge, ran, pub, actualRet, exit, restore⟩

#print axioms exitAt
end NiuePay.A64.Residual.Adapter
