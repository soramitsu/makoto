import CoreVCTable

/-! Check the observed rules version, complete ordered raw inventory,
declaration positions, statement lines and signed integer syntax. The
acceptance test never invokes symbolic proof search. -/
namespace Makoto.S1.CoreVC
open Bridge Windows
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- Ukehi emits signed lower bounds as negative Int literals. The older
u32-only checker rejects such literals. Here the integer sort covers all
of Int, but unknown operators and ill-typed subterms still reject. -/
def inferSigned (bs : List (String × Carrier)) : Term → Option Kind
  | .var i => bs[i]?.map fun b => b.2.kind
  | .int _ => some .int
  | .bool _ => some .bool
  | .add a b | .sub a b | .mul a b =>
    if inferSigned bs a = some .int ∧ inferSigned bs b = some .int then some .int else none
  | .neg a => if inferSigned bs a = some .int then some .int else none
  | .le a b | .lt a b | .ge a b | .gt a b =>
    if inferSigned bs a = some .int ∧ inferSigned bs b = some .int then some .prop else none
  | .eq a b | .ne a b => do
    let k ← inferSigned bs a
    guard (k ≠ .prop ∧ inferSigned bs b = some k)
    return .prop
  | .and a b | .or a b | .imp a b =>
    if inferSigned bs a = some .prop ∧ inferSigned bs b = some .prop then some .prop else none
  | .decide a => if inferSigned bs a = some .prop then some .bool else none
  | _ => none

def formatted (inv : Inventory) : Bool :=
  inv.rules == 2 && decide (inv.goals.map Goal.id).Nodup &&
    inv.goals.all (fun g =>
      (g.claim :: g.hyps).all (fun t => inferSigned g.binders t == some .prop)) &&
    inv.statements == inv.goals.map Goal.lines

def accepts (p : Schema.Program) (n : Nat) (inv : Inventory) : Bool :=
  decide (regenerate p n = some inv.goals) && formatted inv

variable {p : Schema.Program} {n : Nat} {inv other : Inventory} {bytes : CoreBytes.Bytes}

theorem accepted_iff :
    accepts p n inv = true ↔ regenerate p n = some inv.goals ∧ formatted inv = true := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq]

theorem exact_inventory (ok : accepts p n inv = true) :
    inv.rules = 2 ∧ regenerate p n = some inv.goals ∧
    inv.statements = inv.goals.map Goal.lines := by
  obtain ⟨raw,matchOut⟩ := accepted_iff.mp ok
  simp only [formatted,Bool.and_eq_true,beq_iff_eq] at matchOut
  exact ⟨matchOut.1.1.1,raw,matchOut.2⟩

theorem unique (ok : accepts p n inv = true) (ok' : accepts p n other = true) :
    inv = other := by
  obtain ⟨rules,raw,lines⟩ := exact_inventory ok
  obtain ⟨rules',raw',lines'⟩ := exact_inventory ok'
  have same := Option.some.inj (raw.symm.trans raw')
  cases inv
  cases other
  simp only [Inventory.mk.injEq]
  exact ⟨rules.trans rules'.symm,same,
    lines.trans ((congrArg (List.map Goal.lines) same).trans lines'.symm)⟩

theorem changed (ok : accepts p n inv = true) (edit : other ≠ inv) :
    accepts p n other = false :=
  Bool.eq_false_iff.mpr fun accepted => edit (unique accepted ok)

/-- All original obligations suffice for every procedure and every
admitted input, including any private procedure the entry never calls. -/
theorem sound (ok : accepts p n inv = true) (valid : Valid inv.goals) : Checked p n :=
  table_sound (exact_inventory ok).2.1 valid

theorem from_bytes (read : CoreBytes.Projected bytes Schema.decode p)
    (ok : accepts p n inv = true) (valid : Valid inv.goals) :
    ∀ q, CoreBytes.Projected bytes Schema.decode q → Checked q n := by
  intro q again
  cases read.unique again
  exact sound ok valid

theorem malformed :
    inferSigned [("v",.int)] (.le (.int (-2)) (.var 0)) = some .prop ∧
    inferSigned [("v",.int)] (.le (.int (-2)) (.var 1)) = none ∧
    inferSigned [("v",.bool)] (.le (.int (-2)) (.var 0)) = none ∧
    inferSigned [] (.eq (.int 0) (.bool false)) = none ∧
    inferSigned [] (.decide (.int 1)) = none := by decide +kernel

#print axioms block_sound
#print axioms procedure_sound
#print axioms sound
#print axioms from_bytes
end Makoto.S1.CoreVC
