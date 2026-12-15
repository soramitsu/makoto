import DeferredPreserve

/-!
Recover the relation between the returned registers and the last
physical stack bank without using the finish guard. Each LDP at
346 through 351 adds the two equalities for its own pair. The only
allowed entry to this suffix from a branch is at or before 346.
-/
namespace NiuePay.A64.Deferred.Spill.Suffix
open NiuePay.Batch
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

-- The pairs are popped in reverse address order. Slots 128 and 136
-- are live at word 347. Slots 48 and 56 become live at word 352.
private abbrev due (pc : Nat) (p : Nat × Nat) : Prop := 352 ≤ pc + (p.1 - 48) / 16

def Sync (pc : Nat) (s : CPU) : Prop :=
  ∀ p ∈ saves, due pc p → s.x p.2 = s.stack p.1

def branchTarget : Op → Option Nat
  | .jump dest | .bCond _ dest | .cbz _ _ _ dest | .tbnz _ _ dest => some dest
  | _ => none

private def loads (pc a b k : Nat) :=
  decide (a ≠ b ∧ k + 8 < 144) && saves.all fun p =>
    decide (due (pc+1) p →
      (p.2 = a ∧ p.1 = k) ∨ (p.2 = b ∧ p.1 = k+8) ∨
      (p.2 ≠ a ∧ p.2 ≠ b ∧ due pc p))

private def legal (pc : Nat) : Op → Bool
  | .ldp a b r k => r == 31 && loads pc a b k
  | .addSp _ => 352 ≤ pc
  | .ret => true
  | _ => false

private def targets (pc : Nat) : Option Nat → Bool
  | some d => decide (pc + 1 ≤ 346 ∧ d ≤ 346)
  | none => true

private def accept (pc : Nat) (op : Op) : Bool :=
  targets pc (branchTarget op) && (op != .ret || pc == 353) && (pc < 346 || legal pc op)

private def scan : Nat → List Op → Bool
  | _, [] => true
  | pc, op :: ops => accept pc op && scan (pc+1) ops

variable {pc dest : Nat} {s t : CPU} {n : Lengths} {row : Option Row} {op : Op}

private theorem atIndex {ops : List Op} {base : Nat} (good : scan base ops = true)
    (h : ops[pc]? = some op) : accept (base + pc) op = true := by
  induction ops generalizing base pc with
  | nil => simp at h
  | cons a tail ih =>
    obtain ⟨first,rest⟩ := Bool.and_eq_true _ _ |>.mp good
    cases pc with
    | zero =>
      cases Option.some.inj h
      exact first
    | succ i =>
      have go := ih (pc := i) rest h
      rwa [show base + i.succ = (base + 1) + i by omega]

private theorem accepted (site : code pc = some op) :
    targets pc (branchTarget op) = true ∧
    (op != .ret || pc == 353) = true ∧
    (pc < 346 ∨ legal pc op = true) := by
  rw [codeEq] at site
  have full : scan 0 llvm = true := by rfl
  have ok := atIndex full site
  rw [Nat.zero_add, accept, Bool.and_eq_true, Bool.and_eq_true] at ok
  refine ⟨ok.1.1, ok.1.2, ?_⟩
  simpa only [Bool.or_eq_true, decide_eq_true_eq] using ok.2

theorem start (h : pc ≤ 346) (s : CPU) : Sync pc s := by
  intro p mem loaded
  have slots : ∀ q ∈ saves, q.1 ≤ 136 := by decide
  have bound := slots p mem
  unfold due at loaded
  omega

-- These two definitions specialize the CPU's LDP by definitional
-- equality so that both successful stack reads can be inspected.
private def load (cpu : CPU) (off : Nat) : Option Value := do
  guard (off % 8 == 0)
  guard cpu.frame
  if off == 144 then return .desc 7
  guard (off < 144)
  match cpu.stack off with
  | .unknown => none
  | v => return v

private def put (cpu : CPU) (r : Nat) (v : Value) : CPU :=
  {cpu with x := fun j => if j == r then v else cpu.x j}

private theorem same {k : Nat} {v : Value} (h : k < 144) (ok : load s k = some v) :
    v = s.stack k := by
  simp only [load, beq_iff_eq, if_neg (Nat.ne_of_lt h), Option.bind_eq_bind,
             Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,_,_,_,_,read⟩ := ok
  cases eq : s.stack k <;> simp [eq] at read <;> exact read.2.symm

private theorem pair {a b k : Nat} (valid : loads pc a b k = true)
    (ok : transfer n row s (.ldp a b 31 k) = some t) (prior : Sync pc s) :
    Sync (pc+1) t := by
  simp only [loads, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at valid
  obtain ⟨⟨diff, small⟩, all⟩ := valid
  change (load s k).bind (fun x => (load s (k+8)).bind (fun y =>
    some (put (put s a x) b y))) = some t at ok
  obtain ⟨x, first, rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨y, second, after⟩ := Option.bind_eq_some_iff.mp rest
  cases Option.some.inj after
  intro p mem seen
  rcases all p mem seen with ⟨r,off⟩ | ⟨r,off⟩ | ⟨ha,hb,old⟩
  · simp [put, r, off, diff, same (by omega) first]
  · simp [put, r, off, same small second]
  · simpa [put, ha, hb] using prior p mem old

theorem next (site : code pc = some op) (ok : transfer n row s op = some t)
    (prior : Sync pc s) : Sync (pc+1) t := by
  rcases (accepted site).2.2 with before | step
  · exact start before t
  cases op <;> try contradiction
  case ldp a b r k =>
    simp only [legal, Bool.and_eq_true, beq_iff_eq] at step
    obtain ⟨rfl, valid⟩ := step
    exact pair valid ok prior
  case addSp =>
    have past : 352 ≤ pc := of_decide_eq_true step
    simp only [transfer, Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at ok
    obtain ⟨_,_,rfl⟩ := ok
    exact fun p mem _ => prior p mem (Nat.le_trans past (Nat.le_add_right _ _))

theorem below (site : code pc = some op) (isBranch : branchTarget op = some dest) :
    pc+1 ≤ 346 ∧ dest ≤ 346 := by
  have ok := (accepted site).1
  rw [isBranch] at ok
  exact of_decide_eq_true ok

theorem endSync (site : code pc = some .ret) (h : Sync pc s) :
    ∀ p ∈ saves, s.x p.2 = s.stack p.1 := by
  have last := (accepted site).2.1
  simp at last
  subst pc
  intro p mem
  exact h p mem (Nat.le_trans (by decide : 352 ≤ 353) (Nat.le_add_right _ _))

#print axioms start
#print axioms next
#print axioms below
#print axioms endSync
end NiuePay.A64.Deferred.Spill.Suffix
