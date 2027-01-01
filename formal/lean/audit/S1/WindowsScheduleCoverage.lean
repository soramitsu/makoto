import WindowsScheduleRun
import WindowsScheduleStreams

/-! A successful tree contains the actual execution for every initial
    seed. Choices at different switches need not be independent in a
    concrete run. Checking every combination is conservative. -/
namespace Makoto.S1.Cooperative.Network.Explore
open Schema
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
variable {C V : Type}

variable [DecidableEq V] {cur : Raw.Cursor C} {p : Program} {b : Raw.Budget} {c : Codes V}
    {s : System C V} {data : Tapes V} {fuel : Nat} {leaves : List (Leaf C V)}

theorem coverage (ok : explore cur p b c fuel data (hide s) = some leaves) :
    ∃ leaf ∈ leaves, ∃ t xs,
      Route cur p b c s leaf.order xs t ∧ hide t = leaf.state ∧
      Reads data leaf.order xs leaf.rest ∧ xs.length ≤ fuel := by
  induction fuel generalizing data s leaves with
  | zero =>
    rw [explore,show (hide s).pool.stop = s.pool.stop from rfl] at ok
    cases h : s.pool.stop <;> rw [h] at ok <;> try contradiction
    cases Option.some.inj ok
    exact ⟨_,List.mem_cons_self,s,[],.done h,rfl,.nil _,Nat.le_refl _⟩
  | succ k ih =>
    rw [explore,show (hide s).pool.stop = s.pool.stop from rfl] at ok
    cases h : s.pool.stop <;> rw [h] at ok <;> try contradiction
    case returned =>
      cases Option.some.inj ok
      exact ⟨_,List.mem_cons_self,s,[],.done h,rfl,.nil _,Nat.zero_le _⟩
    case live =>
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
      obtain ⟨a,first,all,checked,rfl⟩ := ok
      obtain ⟨part,found,sub⟩ := gathered checked (tick_mem cur p b c s a)
      obtain ⟨leaf,mem,t,xs,path,eq,read,bound⟩ := ih found
      exact ⟨_,List.mem_map.mpr ⟨leaf,sub leaf mem,rfl⟩,t,a::xs,
        .step h path,eq,.cons first read,Nat.succ_le_succ bound⟩

#print axioms coverage
end Makoto.S1.Cooperative.Network.Explore
