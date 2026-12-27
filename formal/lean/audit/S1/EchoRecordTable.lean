import EchoRecordRun
import EchoRecordRule
import StatsCounterRule

/-! Check a set of bodies closed under calls on the original program.
    No function table edits or index reassignment are needed. -/
namespace Makoto.S1.EchoLock.Record
open Schema Raw Raw.Full Raw.Full.Goal Raw.Full.Goal.Package
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096

variable {p : Schema.Program} {g : Func}

theorem rule [Meaning] (ok : accept p g = true) : Composed.BodyRule p g := by
  obtain ⟨base,contract,sp,body⟩ := check ok
  apply ruleOf base contract body
  intro r s x y hr hs hx hy
  obtain ⟨t,run,_,updated⟩ := localRun base sp hr hs hx hy
  exact ⟨t,run,updated⟩

/-- In addition to the ordinary postcondition, establish the executable
    refinement on the returned exclusive slot, using the actual operands. -/
theorem updates [Meaning] (ok : accept p g = true) {vs : List Value} (good : Suits p g vs) :
    ∃ sp t, g.body = some (code sp) ∧ Exec p g (prefixCode sp) (loaded g vs) t 23 ∧
      typed p g t = true ∧ StatsRefinement.Valid p 2 (slot t 0) ∧ Promises p g vs t Full.unit := by
  obtain ⟨base,contract,sp,body⟩ := check ok
  obtain ⟨r,s,x,y,rfl,hr,hs,hx,hy⟩ := argumentsOf base contract good
  obtain ⟨t,run,final,updated⟩ := localRun base sp hr hs hx hy
  have sz := congrArg List.length base.locals
  rw [List.length_map] at sz
  have start : loaded g (Counter.args layout r s x y) = initial r s x y := by
    unfold loaded
    rw [sz]
    rfl
  have root : slot t 0 = StatsRefinement.value layout (min (r+x) top)
      (min (s+y) (min (r+x) top)) := by rw [slot,updated]; rfl
  rw [start]
  exact ⟨sp,t,body,run,final.typed,root.symm ▸ validResult base.stats hr hs hx hy,
    (Counter.promises contract root).mpr ⟨rfl,by omega,rfl⟩⟩

inductive Role where
  | construct
  | record
  | test (expected : List Counter.Row)

abbrev Table := List (Nat × Role)

def matchesRole (p : Schema.Program) (g : Func) : Role → Bool
  | .construct => decide (StatsConstructor.verdict p g = some true)
  | .record => accept p g
  | .test rows => decide (Counter.generate p g = some rows)

def checked (p : Schema.Program) (entries : Table) : Bool :=
  let ids := entries.map Prod.fst
  decide ids.Nodup && entries.all fun (i,role) =>
    (p.fns[i]?).any fun f =>
      Calls.function handed p f && matchesRole p f role &&
        f.body.any fun xs => (calleesIn xs).all (fun j => ids.contains j)

theorem bodyRule [Meaning] {role : Role} (ok : matchesRole p g role = true) :
    Composed.BodyRule p g := by
  intro Q
  cases role with
  | construct =>
    have yes := of_decide_eq_true (show decide (StatsConstructor.verdict p g = some true) = true from ok)
    obtain ⟨c,found,_⟩ := Option.map_eq_some_iff.mp yes
    exact Composed.constructorRule found ((StatsConstructor.verdict_iff
      (by simp [StatsConstructor.goals,found] :
        StatsConstructor.goals p g = some c.questions)).mp yes)
  | record => exact rule ok
  | test rows => exact Counter.rule (rows := rows) (of_decide_eq_true ok)

def Closed (p : Schema.Program) (entries : Table) : Prop :=
  (entries.map Prod.fst).Nodup ∧
  ∀ i role, (i,role) ∈ entries → ∃ f xs, p.fns[i]? = some f ∧ f.body = some xs ∧
    Calls.function handed p f = true ∧ matchesRole p f role = true ∧
    (∀ m : Meaning, @Composed.BodyRule m p f) ∧
    ∀ j ∈ calleesIn xs, j ∈ entries.map Prod.fst

theorem closed {entries : Table} (ok : checked p entries = true) : Closed p entries := by
  simp only [checked,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  refine ⟨ok.1,?_⟩
  intro i role member
  have yes := ok.2 (i,role) member
  simp only [Option.any_eq_true,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem] at yes
  obtain ⟨f,fn,⟨good,tag⟩,xs,body,edges⟩ := yes
  exact ⟨f,xs,fn,body,good,tag,fun _ => bodyRule tag,edges⟩

def verify (bytes : List UInt8) (entries : Table) (fid : Nat) (b : Budget) (fuel : Nat) : Bool :=
  match EchoLock.decode bytes with
  | none => false
  | some p =>
    checked p entries && (entries.map Prod.fst).contains fid &&
      match Calls.enter p fid [] b fuel with
      | .success out => decide (out.value = Full.unit)
      | _ => false

theorem sound {bytes : List UInt8} {entries : Table} {fid fuel : Nat} {b : Budget}
    (ok : verify bytes entries fid b fuel = true) :
    ∃ q out, (∀ u, Represents bytes u ↔ u = q) ∧ Closed q entries ∧
      fid ∈ entries.map Prod.fst ∧ Calls.enter q fid [] b fuel = .success out ∧
      Calls.Ensures q fid [] b fuel out ∧ out.value = Full.unit := by
  unfold verify at ok
  rw [decodeExact] at ok
  split at ok <;> try contradiction
  rename_i q read
  simp only [Bool.and_eq_true,List.contains_iff_mem] at ok
  obtain ⟨⟨all,member⟩,result⟩ := ok
  split at result <;> try contradiction
  rename_i out ran
  exact ⟨q,out,uniqueAt read,closed all,member,ran,Calls.ensured ran,of_decide_eq_true result⟩

end Makoto.S1.EchoLock.Record
