import HostCellConstructorSound
import TaskProgress

/-! Reachable constructor states preserve rights and can make
    progress. For allocation, the local obligations only quantify
    over positive registry identifiers. The lock case still requires
    the scheduler's full callback contract. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor
open Schema Raw.Full SharedCells
open Tasks.Rights (RightsOf Policy Responsive SafeProgress Empty Good Invariant)
set_option autoImplicit false
set_option maxHeartbeats 4700000
set_option maxRecDepth 8192

variable {p : Schema.Program} {b : Raw.Budget} {obs : Machine.Obs} {q entry : Node obs}
    {i t : Nat} {r : Pool obs} {s : Contract obs} {o : Heap.Oracle} {rest : Driver obs}
    {root : Tasks.Tag} {out : Tasks.State (Node obs) Raw.Full.Value Raw.Full.Fault}
    {R : RightsOf (Node obs)}

private theorem keepsEntry {after : Pool obs}
    (active : r.tasks.read i = some (.live t q))
    (fire : Tasks.Fire (machine p b o rest) r i t ((machine p b o rest).dispatch q)
      (.running after))
    (main : ∃ q, r.tasks.read Tasks.mainId = some (.live root q))
    (valid : r.Valid (spec s p b) root) :
    ∃ q, after.tasks.read Tasks.mainId = some (.live root q) := by
  obtain ⟨v,live⟩ := main
  have bound := (valid.tasks.2 _ _ live).1.2
  by_cases same : Tasks.mainId = i
  · subst i
    have eq := (valid.tasks.2 _ _ active).2.1 rfl
    subst t
    generalize (machine p b o rest).dispatch q = a at fire
    cases fire with
    | finish worker => exact False.elim (worker rfl)
    | @join j _ _ _ done =>
      have different : Tasks.mainId ≠ j := by
        intro e
        rw [← e,live] at done
        cases done
      simp [Tasks.Table.put,Tasks.Pool.resume,different]
    | spawnYes => simp [Tasks.Table.push,Tasks.Table.put,Tasks.Pool.resume,Nat.ne_of_lt bound]
    | _ => simp [Tasks.Table.put,Tasks.Pool.resume,Tasks.Pool.replaceCell]
  · exact ⟨v,fire.frame same bound live⟩

theorem rights (all : AllGoals s p b rest)
    (policy : Policy R (machine p b o rest) (spec s p b))
    (apart : Separate entry) (start : s.frame root entry) (empty : Empty R entry)
    (path : Tasks.Reachable (machine p b o rest) (Tasks.initial root entry) out) :
    Invariant R out ∧ out.hasEntry root := by
  induction path with
  | refl => exact ⟨Tasks.Rights.start empty,_,rfl⟩
  | @step _ next prior step ih =>
    cases step with
    | schedule active fire =>
      cases next with
      | running =>
        have valid := sound all apart start o _ prior
        exact ⟨Good.fire ih.1 valid active (policy _ _ (valid.tasks.2 _ _ active).2.2) fire,
          keepsEntry active fire ih.2 valid⟩
      | _ => exact ⟨trivial,trivial⟩

theorem defined (all : AllGoals s p b rest) (valid : r.Valid (spec s p b) root)
    (active : r.tasks.read i = some (.live t q))
    (typed : ((machine p b o rest).dispatch q).Handles r) :
    ((machine p b o rest).dispatch q).Defined r := by
  cases act : (machine p b o rest).dispatch q with
  | withLock j tag call =>
    have goals : ((machine p b o rest).dispatch q).goals (machine p b o rest) (spec s p b) t := by
      obtain ⟨_,apart,h⟩ := (valid.tasks.2 _ _ active).2
      rcases h with ready | pending
      · have obligations := all t q apart ready o
        unfold Goals at obligations
        cases made : make p b q with
        | none =>
          rw [made] at obligations
          simp only [machine,driver,made,fallback,obligations.1]
          exact obligations.2
        | some d => simp [machine,driver,made] at act
      · exact delivered apart pending o rest
    rw [act] at goals typed
    obtain ⟨old,found⟩ := typed
    have inv := (valid.cells.2 _ _ found).2
    obtain ⟨_,_,run⟩ := goals.progress old inv (goals.pre old inv) (fun _ => false)
    exact ⟨_,_,_,found,run⟩
  | _ => trivial

theorem progress (all : AllGoals s p b rest)
    (policy : Policy R (machine p b o rest) (spec s p b))
    (responsive : Responsive (machine p b o rest) (spec s p b))
    (valid : r.Valid (spec s p b) root) (g : Good R r)
    (main : Tasks.Rights.Live r Tasks.mainId) :
    ∃ out, Tasks.Step (machine p b o rest) (.running r) out := by
  obtain ⟨i,⟨tag,v,active⟩,leaf⟩ := g.leaf valid main
  have frame := (valid.tasks.2 _ _ active).2.2
  have rule := policy _ _ frame
  have typed := g.handles active rule
  have ready : ¬((machine p b o rest).dispatch v).Waiting r := by
    intro wait
    cases act : (machine p b o rest).dispatch v <;> rw [act] at wait
    case host =>
      have reply := responsive _ _ frame
      rw [act] at reply
      exact wait reply
    case join j t k =>
      rw [act] at rule
      exact leaf j ⟨t,wait⟩ ⟨t,tag,v,active,rule.1⟩
    all_goals exact wait
  obtain ⟨out,action⟩ := (Tasks.fire_iff (m := machine p b o rest) (i := i) (tag := tag)).mpr
    ⟨typed,ready,defined all valid active typed⟩
  exact ⟨out,.schedule active action⟩

theorem safeProgress (all : AllGoals s p b rest)
    (policy : Policy R (machine p b o rest) (spec s p b))
    (responsive : Responsive (machine p b o rest) (spec s p b))
    (apart : Separate entry) (start : s.frame root entry) (empty : Empty R entry)
    (path : Tasks.Reachable (machine p b o rest) (Tasks.initial root entry) out) :
    SafeProgress R (machine p b o rest) (spec s p b) root out := by
  have valid := sound all apart start o _ path
  cases out with
  | running r =>
    obtain ⟨good,main⟩ := rights all policy apart start empty path
    have g : Good R r := good
    exact ⟨g,fun _ _ _ active => g.handles active (policy _ _ (valid.tasks.2 _ _ active).2.2),
      progress all policy responsive valid g ⟨root,main⟩⟩
  | _ => exact valid

theorem progressFromBytes {bs : List UInt8} (decoded : Raw.decodeAll bs = some p)
    (all : AllGoals s p b rest)
    (policy : Policy R (machine p b o rest) (spec s p b))
    (responsive : Responsive (machine p b o rest) (spec s p b)) :
    (∀ u, Raw.Represents bs u ↔ u = p) ∧
    ∀ t q, Separate q → s.frame t q → Empty R q → ∀ out,
      Tasks.Reachable (machine p b o rest) (Tasks.initial t q) out →
        SafeProgress R (machine p b o rest) (spec s p b) t out :=
  ⟨Raw.uniqueAt decoded,fun _ _ apart start empty _ =>
    safeProgress all policy responsive apart start empty⟩

#print axioms rights
#print axioms defined
#print axioms progress
#print axioms safeProgress
#print axioms progressFromBytes
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor
