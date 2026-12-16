import ClosureAcceptance

/-!
A register footprint check for the adapter and all reached Count returns.
x19 and x20 hold the result pointer and Columns reference. The two
initial blocks also keep the expected count in x21 across the call.
This check covers register destinations, separately from frame contents.
-/
namespace NiuePay.A64.ClosurePreserve
open NiuePay.Batch ColumnMemory ClosureFrame ClosureBridge
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

/-- Destinations of the observed adapter subset. The load and store
forms use offsets without base writeback. BL writes LR. -/
def destinations (w : Nat) : Option (List Nat) :=
  let d := w % 32
  let b := w / 65536 % 32
  let a := w / 32 % 32
  let op := w / 0x400000
  if w ≥ 2^32 then none
  else if w / 0x4000000 == 0x25 then some [30]
  else if w == 0xd65f03c0 || w / 0x1000000 == 0x54 ||
          w / 0x1000000 == 0xb5 then some []
  else if op == 0xa9000000 / 0x400000 || op == 0xf9000000 / 0x400000 then some []
  else if op == 0xa9400000 / 0x400000 then some [d, w / 1024 % 32]
  else if op == 0xf9400000 / 0x400000 || op == 0x91000000 / 0x400000 ||
          op == 0xd1000000 / 0x400000 || w == 0xd350fd2a || w == 0xd37df04c ||
          w / 0x200000 == 0x294 || w / 0x200000 == 0x694 ||
          w == 0xaa0003e0 + 65536*b + d || w == 0x8b000000 + 65536*b + 32*a + d ||
          w == 0xeb000000 + 65536*b + 32*a + d then some [d]
  else none

def safeWord (w : Nat) : Bool :=
  match destinations w with
  | some ds => ds.all (fun r => r < 19 || r > 28)
  | none => false

theorem adapter : AdapterCall.image.all safeWord = true := by rfl

/-- The proof applies to any instruction in the adapter, in either
direction of a branch. Values in other registers are unrestricted. -/
theorem untouched {w : Nat} {ds : List Nat} {r : Nat} (mem : w ∈ AdapterCall.image)
    (ok : destinations w = some ds) (lo : 19 ≤ r) (hi : r ≤ 28) : r ∉ ds := by
  have good := List.all_eq_true.mp adapter w mem
  rw [safeWord, ok] at good
  intro bad
  have outside := List.all_eq_true.mp good r bad
  simp only [Bool.or_eq_true, decide_eq_true_eq] at outside
  omega

/-- Each Count RET has checked the saved tag, including its register
number, on every callee-saved general register in this subset. -/
theorem restored {c : Context} {s : CPU} {out : Outcome Totals}
    (ok : NiuePay.A64.finish c s = some (.ret out)) (r : Nat) (lo : 19 ≤ r) (hi : r ≤ 30) :
    s.x r = .saved r := by
  have h : (!s.frame && s.layout.saved.all fun (_,k) => saved (s.x k) k) = true := by
    apply Classical.byContradiction
    intro h
    simp only [NiuePay.A64.finish, guard, if_neg h] at ok
    cases ok
  have inv : ∀ j : Fin 12, s.layout.saved.any (fun p => p.2 == 19 + j.val) = true := by
    cases s.layout <;> decide
  have listed := inv ⟨r - 19, by omega⟩
  simp only [Nat.add_sub_of_le lo, List.any_eq_true, beq_iff_eq] at listed
  obtain ⟨⟨offset, q⟩, member, eq⟩ := listed
  change q = r at eq
  subst q
  have tag : saved (s.x r) r = true :=
    List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp h).2 (offset, r) member
  cases val : s.x r <;> simp [saved, val] at tag
  rw [tag]

/-- Recover the actual handoff and the CPU reached by the decoded suffix.
Tag interpretation retains the arbitrary incoming x19, x20 and x21 bits. -/
theorem reached {slide : Word} {x : Regs} {m : Memory} {t : Totals}
    {reader : Count.Reader} {out : Outcome Totals} (h : Linked slide x m t reader out) :
    ∃ a c before cpu,
      AdapterCall.handoff slide x m = some a ∧
      ClosureReturn.Reached c before cpu a.args.totals a.args.mem (updated a out) ∧
      NiuePay.A64.finish c cpu = some (.ret out) ∧
      ∀ v : FrameBytes.Values, ∀ r, 19 ≤ r → r ≤ 28 →
        FrameBytes.bits v (cpu.x r) = v.incoming r := by
  obtain ⟨a, sent, _, _, _, _, edge, _⟩ := h
  rcases edge with ⟨_, ok⟩ | ⟨_, _, _, _, _, _, _, ok⟩
  all_goals
    obtain ⟨s, cpu, _, came, ret, _⟩ := ok
    refine ⟨a, _, s, cpu, sent, came, ret, ?_⟩
    intro v r lo hi
    rw [restored ret r lo (by omega)]
    rfl

-- A captured register as the second half of LDP, or as a MOV destination,
-- must end the preservation argument even if all other instructions match.
example : safeWord 0xa94953fd = false := by rfl
example : safeWord 0xaa0003f5 = false := by rfl
example : safeWord 0 = false := by rfl

#print axioms adapter
#print axioms untouched
#print axioms restored
#print axioms reached
end NiuePay.A64.ClosurePreserve
