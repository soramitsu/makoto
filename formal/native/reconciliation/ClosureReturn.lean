import CountLedger

/-!
Connect the CPU reached by the six paired stores to the instruction
that returns to the adapter. Recover x0 and the status from that CPU,
including failure after a nonempty prefix. No arbitrary successful RET
or post-call result registers are supplied by the caller.
-/
namespace NiuePay.A64.ClosureReturn
open NiuePay.Batch ColumnMemory RecordMemory DescriptorMemory AdapterExit AdapterGuard
open Count.Writeback Count.Trace
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {ctx : Context} {s : CPU} {out : Outcome Totals} {p : Word} {m n : Memory}

/-- Step the restore instructions, stopping on the actual RET. -/
def restoreCPU (c : Context) : Nat → Nat → CPU → Option CPU
  | 0, _, _ => none
  | fuel + 1, pc, cpu => do
    let op ← base Count.image pc
    match op with
    | .ret => return cpu
    | .pair _ _ _ _ _ | .mov _ _ | .leave128 =>
      restoreCPU c fuel (pc + 1) (← transfer c cpu op)
    | _ => none

private def permitted : Option Instr → Bool
  | some (.pair _ _ _ _ _) | some (.mov _ _) | some .leave128 => true
  | _ => false

theorem restored {fuel pc : Nat} (lo : 290 ≤ pc) (hi : pc ≤ 298)
    (ok : run (base Count.image) ctx fuel pc s = some (.ret out)) :
    ∃ cpu, restoreCPU ctx fuel pc s = some cpu ∧ finish ctx cpu = some (.ret out) := by
  induction fuel generalizing pc s with
  | zero => cases ok
  | succ fuel ih =>
    by_cases last : pc = 298
    · subst pc
      have final : base Count.image 298 = some .ret := rfl
      rw [run, final] at ok
      exact ⟨s, by rw [restoreCPU, final]; rfl, ok⟩
    have kinds : ∀ i : Fin 8, permitted (base Count.image (290 + i.val)) = true :=
      by decide +kernel
    have kind : permitted (base Count.image pc) = true := by
      simpa only [Nat.add_sub_of_le lo] using kinds ⟨pc - 290, by omega⟩
    have skip : (pc + 1 == s.layout.loopPC) = false := by
      have bound : s.layout.loopPC ≤ 64 := by cases s.layout <;> decide
      exact beq_eq_false_iff_ne.mpr (by omega)
    have both : run (base Count.image) ctx (fuel+1) pc s =
          (base Count.image pc).bind (fun op =>
            (transfer ctx s op).bind (run (base Count.image) ctx fuel (pc+1))) ∧
        restoreCPU ctx (fuel+1) pc s =
          (base Count.image pc).bind (fun op =>
            (transfer ctx s op).bind (restoreCPU ctx fuel (pc+1))) := by
      rw [run, restoreCPU]
      generalize base Count.image pc = item at kind ⊢
      cases item with
      | none => cases kind
      | some op =>
        cases op <;> simp only [permitted] at kind <;> try contradiction
        all_goals
          simp only [bind, Option.bind_some, skip, Bool.false_eq_true, if_false]
          all_goals first | contradiction | (constructor <;> first | trivial | rfl)
    rw [both.1, Option.bind_eq_some_iff] at ok
    obtain ⟨op, decoded, done⟩ := ok
    obtain ⟨u, step, rest⟩ := Option.bind_eq_some_iff.mp done
    obtain ⟨cpu, found, ret⟩ := ih (by omega) (by omega) rest
    exact ⟨cpu, by rw [both.2, decoded]; simp only [Option.bind_some, step, found], ret⟩

/-- The return CPU belongs to this particular store execution. -/
def Reached (c : Context) (before cpu : CPU) (tp : Word) (mem after : Memory) : Prop :=
  ∃ u, Count.Writeback.execute Count.image c before tp mem = some (u, after) ∧
    restoreCPU c 9 290 u = some cpu

theorem afterStores (ok : throughReturn Count.image ctx s p m = some (.ret out, n)) :
    ∃ cpu, Reached ctx s cpu p m n ∧ finish ctx cpu = some (.ret out) := by
  simp only [throughReturn, bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ok
  obtain ⟨⟨u, mem⟩, stores, e, done, eq⟩ := ok
  cases eq
  obtain ⟨cpu, restore, ret⟩ := restored (by decide) (by decide) done
  exact ⟨cpu, ⟨u, stores, restore⟩, ret⟩

theorem values (ret : finish ctx s = some (.ret out)) :
    scalar ctx (s.x 0) = some out.accepted ∧
    statusBits (s.x 1) = some (BitVec.ofNat 64 out.code) ∧
    s.x 30 = .saved 30 := by
  refine ⟨?_, ?_, AdapterCall.returnLink ret⟩
  all_goals
    simp only [finish, bind, Option.bind_eq_some_iff] at ret
    obtain ⟨_, _, status⟩ := ret
    split at status <;> try contradiction
    all_goals
      repeat' split at status
      all_goals
        simp only [Option.bind_some, Option.bind_none, Option.bind_eq_some_iff,
          Option.pure_def, Option.some.injEq, Exit.ret.injEq] at status <;> try contradiction
      all_goals
        first
        | obtain ⟨_, _, _, accepted, rfl⟩ := status
        | obtain ⟨_, accepted, rfl⟩ := status
        simp_all [statusBits]

#print axioms restored
#print axioms afterStores
#print axioms values
end NiuePay.A64.ClosureReturn
