import CoreVCNativeJobs
import CoreVCNativeInventory

/-! A single acceptance test for the direct scalar tables. It consumes the
packed Core bytes, statement lines and ordered native receipts. No raw
goals, translated terms, matrices or derivations are verifier inputs. -/
namespace Makoto.S1.CoreVC.Native.Verify
open Bridge NativeProof EvidenceReplay Windows
set_option autoImplicit false
set_option maxHeartbeats 3000000

inductive Mode where
  | straight
  | ranked (rank : Calls.Rank)
  | recursive (rank : Calls.Rank)
  | loops

def Mode.goals (p : Schema.Program) (n : Nat) : Mode → Option (List Goal)
  | .straight => CoreVC.regenerate p n
  | .ranked rank => Calls.regenerate p rank n
  | .recursive rank => Calls.Rec.regenerate p rank n
  | .loops => Loop.regenerate p n

def Mode.accepts (p : Schema.Program) (n : Nat) (inv : Inventory) : Mode → Bool
  | .straight => CoreVC.accepts p n inv
  | .ranked rank => Calls.accepts p rank n inv
  | .recursive rank => Calls.Rec.accepts p rank n inv
  | .loops => Loop.accepts p n inv

def Mode.Checked (p : Schema.Program) (n : Nat) : Mode → Prop
  | .straight => CoreVC.Checked p n
  | .ranked rank => Calls.Checked p rank n
  | .recursive _ => Calls.Rec.Checked p n
  | .loops => Loop.Checked p n

/-- The association of these fields to the released package is external.
The verifier compares the regenerated statement lines with this list. -/
structure Release where
  core : CoreBytes.Bytes
  rules : Nat
  statements : List (List String)
  base : Bytes
  receipts : List Receipt

def Release.inventory (r : Release) (gs : List Goal) : Inventory := ⟨r.rules,gs,r.statements⟩

/-- The JSON witness and the numeric control inputs can be untrusted. -/
structure Proposal where
  depth : Nat
  tree : CoreJson.J
  plans : List Plan

def verify (kernel : DirectAffineGoal.Kernel) (m : Mode) (n : Nat)
    (r : Release) (w : Proposal) : Bool :=
  decide (CoreBytes.encode w.depth w.tree = some r.core) &&
  match Schema.decode w.tree with
  | none => false
  | some p =>
    match m.goals p n with
    | none => false
    | some gs => formatted (r.inventory gs) && series kernel r.base gs r.receipts w.plans

variable {p q : Schema.Program} {n : Nat} {inv : Inventory} {m : Mode}
  {k : DirectAffineGoal.Kernel} {r : Release} {w : Proposal} {gs : List Goal}

theorem mode_iff : m.accepts p n inv = true ↔ m.goals p n = some inv.goals ∧ formatted inv = true := by
  cases m with
  | straight => exact CoreVC.accepted_iff
  | ranked => exact Calls.accepted_iff
  | recursive => exact Calls.Rec.accepted_iff
  | loops => exact Loop.accepted_iff

theorem execute (ok : m.accepts p n inv = true) (proofs : Valid inv.goals) : m.Checked p n := by
  cases m with
  | straight => exact CoreVC.sound ok proofs
  | ranked rank => exact Calls.sound (r := rank) ok proofs
  | recursive rank => exact Calls.Rec.sound (r := rank) ok proofs
  | loops => exact Loop.sound ok proofs

theorem verify_iff : verify k m n r w = true ↔
    CoreBytes.encode w.depth w.tree = some r.core ∧
    ∃ p gs, Schema.decode w.tree = some p ∧ m.accepts p n (r.inventory gs) = true ∧
      series k r.base gs r.receipts w.plans = true := by
  rw [verify,Bool.and_eq_true,decide_eq_true_eq]
  apply and_congr_right
  intro _
  cases read : Schema.decode w.tree with
  | none => simp
  | some prog =>
    cases generated : m.goals prog n with
    | none => simp [mode_iff,generated]
    | some goals => simp [mode_iff,generated,Release.inventory,and_assoc]

theorem extract (ok : verify k m n r w = true) :
    ∃ p gs, CoreBytes.Projected r.core Schema.decode p ∧
      m.accepts p n (r.inventory gs) = true ∧
      gs.length = w.plans.length ∧ Each (Certified k r.base) gs r.receipts := by
  obtain ⟨encoded,p,gs,decoded,accepted,done⟩ := verify_iff.mp ok
  exact ⟨p,gs,⟨w.depth,w.tree,encoded,decoded⟩,accepted,complete_list done⟩

/-- There exists a projection. Every projection of those bytes satisfies
the complete table theorem for the selected mode. -/
theorem sound (ok : verify k m n r w = true) :
    (∃ p, CoreBytes.Projected r.core Schema.decode p) ∧
    ∀ q, CoreBytes.Projected r.core Schema.decode q → m.Checked q n := by
  obtain ⟨p,gs,read,accepted,_,certs⟩ := extract ok
  refine ⟨⟨p,read⟩,?_⟩
  intro q observed
  cases read.unique observed
  exact execute accepted (all_valid certs)

/-- The verifier cannot accept an omitted, unbound or repeated payload.
The order of the visible IDs follows the regenerated table. -/
theorem inventory (ok : verify k m n r w = true) :
    ∃ p gs, CoreBytes.Projected r.core Schema.decode p ∧ m.goals p n = some gs ∧
      r.rules = 2 ∧ r.statements = gs.map Goal.lines ∧ Valid gs ∧
      gs.length = w.plans.length ∧ gs.length = r.receipts.length ∧
      (r.receipts.map Receipt.bytes).Nodup ∧
      (r.receipts.map Receipt.bytes).mapM identityOf = some (sequenceOf r.base gs r.receipts) := by
  obtain ⟨p,gs,read,accepted,len,certs⟩ := extract ok
  obtain ⟨regen,fmt⟩ := mode_iff.mp accepted
  have led := ledger fmt certs
  simp only [formatted,Bool.and_eq_true,beq_iff_eq] at fmt
  exact ⟨p,gs,read,regen,fmt.1.1.1,fmt.2,all_valid certs,len,led⟩

theorem bad_encoding (bad : CoreBytes.encode w.depth w.tree ≠ some r.core) :
    verify k m n r w = false :=
  Bool.eq_false_iff.mpr fun ok => bad (verify_iff.mp ok).1

theorem bad_inventory (read : CoreBytes.Projected r.core Schema.decode p)
    (goals : m.goals p n = some gs)
    (bad : r.rules ≠ 2 ∨ r.statements ≠ gs.map Goal.lines ∨ ¬ Valid gs ∨
      gs.length ≠ w.plans.length ∨ gs.length ≠ r.receipts.length ∨
      ¬ (r.receipts.map Receipt.bytes).Nodup) :
    verify k m n r w = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  obtain ⟨q,hs,observed,regen,rules,lines,valid,len,count,nd,_⟩ := inventory ok
  cases read.unique observed
  cases Option.some.inj (goals.symm.trans regen)
  rcases bad with e | e | e | e | e | e <;> contradiction

#print axioms mode_iff
#print axioms execute
#print axioms verify_iff
#print axioms extract
#print axioms sound
#print axioms inventory
#print axioms bad_encoding
#print axioms bad_inventory

end Makoto.S1.CoreVC.Native.Verify
