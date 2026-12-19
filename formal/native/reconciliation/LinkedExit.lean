import LinkedClosure

/-!
Fetch the adapter BL and its complete continuation from the linked image.
The incoming SP is register 31. Restore the saved FP and LR by reading
the post-call byte memory, including on a nonzero batch status.
-/
namespace NiuePay.A64.Residual.Fetch.AdapterExit
open NiuePay.Batch Bytes Arguments
open CallerInput.A64
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

def continuation (slide : Word) :=
  slide + ClosureCalls.address AdapterCall.start 72

theorem branch (slide : Word) :
    ClosureCalls.jump Mach.adapterWords AdapterCall.start slide 71 =
      some (slide + AdapterCall.batch, continuation slide) := by
  exact AdapterCall.relocate (w := AdapterCall.callWord)
    (pc := ClosureCalls.address AdapterCall.start 71)
    (dest := AdapterCall.batch) (lr := ClosureCalls.address AdapterCall.start 72) rfl slide

structure Return where
  x : Registers
  pc : Word

def put (x : Registers) (r : Nat) (v : Word) : Registers :=
  fun j => if j = r then v else x j

/-- MOV X, nonnegative offset LDP X, unshifted ADD immediate, terminal RET X.
Register 31 has SP semantics for the LDP base and ADD. Reject XZR operands. -/
def execute (m : Memory) : List Nat → Registers → Option Return
  | [], _ => none
  | w :: tail, y =>
    let d := w % 32
    let a := w / 32 % 32
    let b := w / 65536 % 32
    let r := w / 1024 % 32
    let imm := w / 32768 % 128
    if w == 0xaa0003e0 + 65536 * b + d && d != 31 && b != 31 then
      execute m tail (put y d (y b))
    else if w / 0x400000 == 0xa9400000 / 0x400000 && imm < 64 &&
        d != 31 && r != 31 && d != r then do
      let first ← Stores.readWord m (y a) imm
      let second ← Stores.readWord m (y a) (imm+1)
      execute m tail (put (put y d first) r second)
    else if w / 0x400000 == 0x91000000 / 0x400000 then
      execute m tail (put y d (y a + BitVec.ofNat 64 (w / 1024 % 4096)))
    else if w == 0xd65f0000 + 32 * a && a != 31 && tail.isEmpty then
      some ⟨y, y a⟩
    else none

def restored (y : Registers) (fp lr sp : Word) : Registers :=
  put (put (put (put (put y 4 (y 0)) 29 fp) 30 lr) 31 sp) 0 (y 0)

theorem reduction (m : Memory) (y : Registers) :
    execute m (Mach.adapterWords.drop 72) y = (do
      let fp ← Stores.readWord m (y 31) 18
      let lr ← Stores.readWord m (y 31) 19
      return ⟨restored y fp lr (y 31 + 160), lr⟩) := by rfl

private theorem saved {m after : Memory} {base sp v : Word} {j : Nat}
    (fr : Stores.Framed base m after) (fit : sp.toNat + 160 ≤ 2^64)
    (sep : Stores.Separate base sp.toNat 160) (hj : j < 20) (old : AtWord m sp j v) :
    Stores.readWord after sp j = some v := by
  apply littleEndian
  intro k hk
  rw [fr, old k hk]
  unfold Stores.outside Stores.address Stores.slotAddress
  have addr : (sp + BitVec.ofNat 64 (8*j) + BitVec.ofNat 64 k).toNat =
      sp.toNat + 8*j + k := by
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show 8*j < 2^64 by omega),
        Nat.mod_eq_of_lt (show sp.toNat + 8*j < 2^64 by omega),
        Nat.mod_eq_of_lt (show k < 2^64 by omega), Nat.mod_eq_of_lt (by omega)]
  rw [addr]
  unfold Stores.Separate at sep
  omega

/-- Reify the .done projection of Physical.finish. Keep every scratch
value arbitrary. X30 at batch entry is the LR written by the adapter BL. -/
def returned (scratch x : Registers) (sp lr : Word) (out : Outcome Totals) : Registers :=
  fun j => if j = 0 then out.accepted else if j = 1 then BitVec.ofNat 64 out.code
    else if j = 31 then sp else if j = 30 then lr else if 18 ≤ j then x j else scratch j

structure Restores (caller : Registers) (out : Outcome Totals) (ret : Return) : Prop where
  pc : ret.pc = caller 30
  lr : ret.x 30 = caller 30
  fp : ret.x 29 = caller 29
  sp : ret.x 31 = caller 31
  preserved : ∀ j, 18 ≤ j → j ≤ 28 → ret.x j = caller j
  count : ret.x 0 = out.accepted
  status : ret.x 1 = BitVec.ofNat 64 out.code
  observed : (ret.x 0, BitVec.ofNat 8 (ret.x 1).toNat) =
    (out.accepted, BitVec.ofNat 8 out.code)

variable {m : Memory} {x caller : Registers} {sp last : Word} {a : Inputs}
    {s : Totals} {data : Data} {result : Stores.ResultBytes}

theorem restore (fit : sp.toNat + 160 = (caller 31).toNat)
    (sep : Stores.Separate (x 0) sp.toNat 160)
    (fp : AtWord m sp 18 (caller 29)) (lr : AtWord m sp 19 (caller 30))
    (keep : ∀ j, 18 ≤ j → j ≤ 28 → x j = caller j)
    (pub : Stores.Published m (x 0) sp a.bases a.lengths data result)
    (scratch : Registers) (slide : Word) :
    ∃ ret, execute result.after (Mach.adapterWords.drop 72)
        (returned scratch x sp (continuation slide) result.out) = some ret ∧
      Restores caller result.out ret := by
  have bound : sp.toNat + 160 ≤ 2^64 := by rw [fit]; exact Nat.le_of_lt (caller 31).isLt
  have pop : sp + 160 = caller 31 := by
    apply BitVec.toNat_inj.mp
    rw [BitVec.toNat_add]
    change (sp.toNat + 160) % 2^64 = _
    rw [fit, Nat.mod_eq_of_lt (caller 31).isLt]
  let y := returned scratch x sp (continuation slide) result.out
  refine ⟨⟨restored y (caller 29) (caller 30) (caller 31), caller 30⟩, ?_,
    rfl, rfl, rfl, rfl, ?_, rfl, rfl, ?_⟩
  · rw [reduction, show returned scratch x sp (continuation slide) result.out 31 = sp by rfl,
      saved pub.other bound sep (by decide) fp, saved pub.other bound sep (by decide) lr, pop]
    rfl
  · intro j lo hi
    simp [restored, put, y, returned, lo, keep j lo hi, show j ≠ 0 by omega,
      show j ≠ 1 by omega, show j ≠ 4 by omega, show j ≠ 29 by omega,
      show j ≠ 30 by omega, show j ≠ 31 by omega]
  · change (_, BitVec.ofNat 8 (BitVec.ofNat 64 result.out.code).toNat) = _
    rw [BitVec.toNat_ofNat]
    congr 1
    apply BitVec.toNat_inj.mp
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 2^8 ∣ 2^64)]

open Adaptive (Stop)
open Physical (Context CPU)
open Publication (LogState)

/-- Keep a witness to the return instruction even though the linked batch
API intentionally projects the final machine state to totals, X0 and X1. -/
def Witness (out : Outcome Totals) :=
  ∃ ctx s, Physical.finish ctx s 0xd65f03c0 = some (.done out)

private def Origin : Stop → Prop
  | .loop .. => True
  | .done out => Witness out

private theorem splitJump {ctx : Context} {st : LogState} {pc w dst : Nat}
    {yes no : LogState → Stores.Result} {v : Stop × Stores.Log}
    (ok : Publication.jump ctx st pc w dst yes no = some v) :
    yes st = some v ∨ no st = some v := by
  simp only [Publication.jump, Publication.choose, bind] at ok
  repeat' first
    | exact Or.inl ok
    | exact Or.inr ok
    | contradiction
    | simp only [Option.bind_eq_some_iff] at ok
    | obtain ⟨_, _, ok⟩ := ok
    | split at ok

private theorem origin {b : Bool} {pc : Nat} {h : Handler}
    (flow : Flow b pc h) {ctx : Context} {st : LogState}
    {stop : Stop} {log : Stores.Log} (ok : h ctx st = some (stop, log)) :
    Origin stop := by
  induction flow generalizing st with
  | stop pc head word =>
    simp only [Publication.loop, Option.map_eq_some_iff] at ok
    obtain ⟨cut, hit, eq⟩ := ok
    cases eq
    unfold Physical.loop at hit
    cases head <;> simp only [bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hit
    all_goals
      repeat' first | exact True.intro | obtain ⟨_, _, hit⟩ := hit | cases hit
  | linear _ _ _ _ _ ih | vector _ _ ih =>
    simp only [bind, Option.bind_eq_some_iff] at ok
    obtain ⟨_, _, next⟩ := ok
    exact ih next
  | goto _ _ _ _ _ _ ih =>
    rcases splitJump ok with taken|never
    · exact ih taken
    · contradiction
  | branch _ _ _ _ _ _ _ ih yes =>
    rcases splitJump ok with taken|fall
    · exact ih taken
    · exact yes fall
  | done _ =>
    simp only [Publication.finish, Option.map_eq_some_iff] at ok
    obtain ⟨cut, hit, eq⟩ := ok
    cases eq
    cases stop with
    | loop => exact True.intro
    | done => exact ⟨_, _, hit⟩

private theorem iterated (p : Program) (n : Lengths) (s : Totals)
    (load : Nat → Option Row) (fuel : Nat) {start : Stop} {log trace : Stores.Log}
    {out : Outcome Totals} (origin0 : Origin start)
    (ok : iterate p n s load fuel (some (start,log)) = some (out,trace)) :
    Witness out := by
  induction fuel generalizing start log with
  | zero =>
    cases start <;> simp only [iterate, Option.some.injEq, Prod.mk.injEq] at ok
    · rw [← ok.1]; exact origin0
    · contradiction
  | succ fuel ih =>
    cases start with
    | done =>
      simp only [iterate, Option.some.injEq, Prod.mk.injEq] at ok
      rw [← ok.1]; exact origin0
    | loop h i d =>
      simp only [iterate, bind, Option.bind_eq_some_iff] at ok
      obtain ⟨row, _, ⟨stop,events⟩, ran, next⟩ := ok
      apply ih _ next
      cases h
      · exact origin p.a ran
      · exact origin p.b ran
      · exact origin p.c ran

theorem witness (p : Program) (ok : call p m x sp = some result) : Witness result.out := by
  simp only [call, bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ok
  obtain ⟨inputs, _, totals, _, changes, _, ⟨out,trace⟩, run, eq⟩ := ok
  cases eq
  cases first : p.start ⟨.entry,inputs.lengths,totals,0,⟨0,0,0,0,0,0,0,0⟩,changes⟩
      ⟨Physical.call,[]⟩ with
  | none => rw [first, iterate] at run; contradiction
  | some pair =>
    rw [first] at run
    exact iterated _ _ _ _ _ (origin p.init first) run

private theorem guardTrue {p : Prop} [Decidable p] {u : Unit}
    (ok : (guard p : Option Unit) = some u) : p := by
  unfold guard at ok
  split at ok
  · assumption
  · contradiction

private theorem savedX {c : Physical.Cell} {j : Nat}
    (h : (c == .savedX j) = true) : c = .savedX j := by
  cases c <;> try contradiction
  rename_i i
  change (i == j) = true at h
  rw [beq_iff_eq.mp h]

private theorem savedD {c : Physical.Cell} {j : Nat}
    (h : (c == .savedD j) = true) : c = .savedD j := by
  cases c <;> try contradiction
  rename_i i
  change (i == j) = true at h
  rw [beq_iff_eq.mp h]

private theorem numeric (b : Physical.Layout) (ctx : Context) {c : Physical.Cell}
    (h : c.numeric = true) : Physical.value b ctx c = some (c.number ctx) := by
  cases c <;> first | contradiction | rfl

/-- The projected bank agrees with the physical RET state on each register
read by the adapter or retained in the calling convention. -/
structure Callee (b : Physical.Layout) (y : Registers) (sp lr : Word)
    (out : Outcome Totals) (ctx : Context) (s : CPU) : Prop where
  done : Physical.finish ctx s 0xd65f03c0 = some (.done out)
  stack : Physical.slot b.bottom s.sp = sp
  link : Physical.value b ctx (s.x 30) = some lr
  preserved : ∀ j, 18 ≤ j → j ≤ 30 → Physical.value b ctx (s.x j) = some (y j)
  vectors : ∀ j, 8 ≤ j → j ≤ 15 → Physical.value b ctx (s.vec j) = some (b.vec j)
  count : Physical.value b ctx (s.x 0) = some (y 0)
  status : Physical.value b ctx (s.x 1) = some (y 1)

def layoutAt (x vec : Registers) (sp lr last : Word) (b : Bases) : Physical.Layout :=
  ⟨put x 30 lr,vec,last,sp - 544,b⟩

theorem callee {out : Outcome Totals} (h : Witness out) (x vec scratch : Registers)
    (sp lr last : Word) (b : Bases) :
    ∃ ctx s, Callee (layoutAt x vec sp lr last b) (returned scratch x sp lr out)
      sp lr out ctx s := by
  obtain ⟨ctx, s, done⟩ := h
  have constraints := done
  simp only [Physical.finish, bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq, Stop.done.injEq] at constraints
  obtain ⟨_, frame, _, _, _, xs, _, ds, _, values, _, _, eq⟩ := constraints
  have spEq := (guardTrue frame).2
  have agree (j : Nat) (lo : 18 ≤ j) (hi : j ≤ 30) : s.x j = .savedX j := by
    have tag := List.all_eq_true.mp (guardTrue xs) (j-18) (List.mem_range.mpr (by omega))
    rw [Nat.add_sub_of_le lo] at tag
    exact savedX tag
  cases eq
  refine ⟨ctx, s, done, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [spEq]
    exact BitVec.sub_add_cancel sp 544
  · rw [agree 30 (by decide) (by decide)]
    rfl
  · intro j lo hi
    rw [agree j lo hi]
    simp [Physical.value, returned, layoutAt, put, lo, show j ≠ 31 by omega,
      show j ≠ 0 by omega, show j ≠ 1 by omega]
  · intro j lo hi
    have tag := List.all_eq_true.mp (guardTrue ds) (j-8) (List.mem_range.mpr (by omega))
    rw [Nat.add_sub_of_le lo] at tag
    rw [savedD tag]
    rfl
  · exact numeric _ _ (Bool.and_eq_true_iff.mp (guardTrue values)).1
  · rw [numeric _ _ (Bool.and_eq_true_iff.mp (guardTrue values)).2]
    change some ((s.x 1).number ctx) = some (BitVec.ofNat 64 ((s.x 1).number ctx).toNat)
    simp

/-- From adapter word 71 to the Rust return address. The setup supplies
the saved frame bytes, preserved registers and incoming batch ABI.
The result, memory, callee RET and adapter RET come from the same call. -/
theorem linkedExit (p : Program) (slide : Word) (vec scratch : Registers)
    (abi : Convention m x sp last a)
    (layout : Stores.Layout m (x 0) sp s a.bases a.lengths data)
    (fit : sp.toNat + 160 = (caller 31).toNat)
    (sep : Stores.Separate (x 0) sp.toNat 160)
    (fp : AtWord m sp 18 (caller 29)) (lr : AtWord m sp 19 (caller 30))
    (keep : ∀ j, 18 ≤ j → j ≤ 28 → x j = caller j) :
    ∃ result ret ctx cpu,
      ClosureCalls.jump Mach.adapterWords AdapterCall.start slide 71 =
        some (slide + AdapterCall.batch, continuation slide) ∧
      call p m x sp = some result ∧
      AdaptiveBatch.execute (AdaptiveBatch.implementation .residual) a.lengths s data =
        some result.out ∧
      BatchPost a.lengths s (AdaptiveBatch.rows data 0 a.lengths.kind.toNat) result.out ∧
      Stores.Published m (x 0) sp a.bases a.lengths data result ∧
      decode result.after x sp = some a ∧
      Callee (layoutAt x vec sp (continuation slide) last a.bases)
        (returned scratch x sp (continuation slide) result.out)
        sp (continuation slide) result.out ctx cpu ∧
      execute result.after (Mach.adapterWords.drop 72)
        (returned scratch x sp (continuation slide) result.out) = some ret ∧
      Restores caller result.out ret := by
  obtain ⟨result, called, ran, post, pub, decoded⟩ := linked p abi layout
  obtain ⟨ctx, cpu, endState⟩ :=
    callee (witness p called) x vec scratch sp (continuation slide) last a.bases
  obtain ⟨ret, ranExit, restoredRegs⟩ :=
    restore fit sep fp lr keep pub scratch slide
  exact ⟨result, ret, ctx, cpu, branch slide, called, ran, post, pub, decoded,
    endState, ranExit, restoredRegs⟩

#print axioms branch
#print axioms reduction
#print axioms restore
#print axioms witness
#print axioms callee
#print axioms linkedExit
end NiuePay.A64.Residual.Fetch.AdapterExit
