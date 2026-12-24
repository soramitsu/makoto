import MemoryCallsSites

/-! Run the observed programs in place of the reference load/store action
on the full loaded run. The caller may vary LSE2 and DEVPAGE2 with state.
Feature tests are parameters. There is no branch to the reference
memory implementation if the observed table or a load fails. -/
namespace NiuePay.MemoryCalls
open SailFields (Call)
open RetailDecode (Memory Effect)
open Trajectory
open Trajectory.Flat (State fetch layout boot Allowed reserved)
open Trajectory.Dispatch (Origin)
open Trajectory.RetailTrajectory (table sourceRows)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 30000000

def generated : Origin → Bool
  | .sail => false
  | .generated => true

def invoke (o : Origin) (lse dev : State → Bool) (s : State) (req : Call) :
    Body.Action → Option State
  | .mem _ => do
    let ps ← lookup req
    let wire := (ps.side (generated o)).pick (lse s) false
    let env : Parts.Env := ⟨generated o,lse s,dev s⟩
    return applySingles env s (← Parts.drive env (inflate s.regs) s.bytes wire)
  | a => (Condition.issue o (inflate s.regs) s.bytes s.pc a).map (Flat.commit s)

def step (o : Origin) (lse dev : State → Bool) (s : State) : Option State := do
  let word ← fetch s.bytes s.pc
  let req ← Body.request o word
  invoke o lse dev s req (← Body.action s.pc req)

def advance (o : Origin) (lse dev : State → Bool) : Nat → State → Option State :=
  Nat.rec some (fun _ rest s => (step o lse dev s).bind rest)

private theorem invokes {s : State} {req : Call} {a : Body.Action} {e : Effect} {tree : Effects.Tree}
    (origin : Origin) (lse dev : State → Bool) (act : Body.action s.pc req = some a)
    (found : Effects.lookup req = some tree)
    (fired : Condition.issue origin (inflate s.regs) s.bytes s.pc a = some e) :
    invoke origin lse dev s req a = some (Flat.commit s e) := by
  cases a with
  | mem p =>
    rw [Condition.issued,Body.verifiedEq] at fired
    obtain ⟨off,offset,_⟩ := bound act found
    obtain ⟨t,data,_⟩ := issued offset fired
    obtain ⟨_,ps,_,got,_,_,all⟩ := exactCalls act found fired t data
    obtain ⟨z,_,_,_,_,inner⟩ := all (generated origin) (lse s)
    obtain ⟨ok,installed,_⟩ := inner (dev s)
    simp only [invoke,got,bind,Option.bind_some,ok,installed]
    rfl
  | _ => simp only [invoke,fired,Option.map_some]

theorem localStep {s : State} {w : Nat} {e : Effect}
    (origin : Origin) (lse dev : State → Bool) (read : fetch s.bytes s.pc = some w)
    (site : (s.pc,w) ∈ HiddenRegisters.sites) (fired : Condition.effect origin s = some e) :
    ∃ req, (∀ o, Body.request o w = some req) ∧ Exact req s e ∧
      step origin lse dev s = some (Flat.commit s e) := by
  obtain ⟨req,a,asked,act,_⟩ := Body.agreement site
  obtain ⟨tree,found,_⟩ := Effects.reached site (asked .sail)
  simp only [Condition.effect,read,asked,act,bind,Option.bind_some] at fired
  have ran := invokes origin lse dev act found fired
  rw [Condition.issued,Body.verifiedEq] at fired
  refine ⟨req,asked,exactCalls act found fired,?_⟩
  simp only [step,read,asked,act,bind,Option.bind_some,ran]

variable {img : Image} {n i : Nat} {x y : Machine} {o : Origin}

private theorem located (ok : projected o img i x = some y) :
    SailPath.located x.1.pc = true := by
  apply Classical.byContradiction
  intro bad
  simp [projected,guard,bad,failure] at ok

theorem simulation (origin : Origin) (lse dev : State → Bool)
    (ok : projected o img i x = some y) (extra : Memory) :
    step origin lse dev (layout img extra x) = some (layout img extra y) := by
  obtain ⟨e,retired,effect⟩ := Flat.retired ok
  have fired : Condition.effect origin (layout img extra x) = some e := by
    rw [Condition.effectEq,Body.effects origin ok,effect]
  obtain ⟨_,_,_,ran⟩ := localStep origin lse dev (Flat.fetched (located ok))
    (Dispatch.loaded (located ok)) fired
  rw [ran,Flat.commitEq retired]

theorem trajectory (origin : Origin) (lse dev : State → Bool)
    (ok : run (projected o img) n i x = some y) (extra : Memory) :
    advance origin lse dev n (layout img extra x) = some (layout img extra y) := by
  induction n generalizing x i with
  | zero =>
    change some x = some y at ok
    cases ok
    rfl
  | succ n ih =>
    change (projected o img i x).bind (run (projected o img) n (i+1)) = some y at ok
    obtain ⟨u,first,rest⟩ := Option.bind_eq_some_iff.mp ok
    change (step origin lse dev (layout img extra x)).bind (advance origin lse dev n) = _
    rw [simulation origin lse dev first]
    exact ih rest

theorem everyStep (j : Nat) (lt : j < 20069979) :
    ∃ (u v : Machine), ∃ e req, Allowed j e ∧ SailMemory.Loads e ∧
      (∀ o, Body.request o (RetailTrace.word RetailTraceData.pages u.1.pc) = some req) ∧
      ∀ extra, Exact req (layout table extra u) e ∧
        (∀ a, ¬ reserved a → (layout table extra u).bytes a = (boot extra).bytes a) ∧
        ∀ origin lse dev,
          advance origin lse dev j (boot extra) = some (layout table extra u) ∧
          step origin lse dev (layout table extra u) = some (layout table extra v) ∧
          Flat.commit (layout table extra u) e = layout table extra v := by
  obtain ⟨_,ok,_⟩ := Option.map_eq_some_iff.mp (RetailTrajectory.agreement .sail).2
  obtain ⟨u,v,lead,edge⟩ := Flat.cutRun ok j lt
  rw [Nat.zero_add] at edge
  obtain ⟨e,safe,reads,record⟩ := SailMemory.retired edge
  obtain ⟨req,a,asked,act,_⟩ := Body.agreement (Dispatch.loaded (located edge))
  obtain ⟨tree,found,_⟩ := Effects.reached (Dispatch.loaded (located edge)) (asked .sail)
  refine ⟨u,v,e,req,Flat.restrict safe,reads,asked,fun extra =>
    ⟨?_,Flat.frame table extra u Trajectory.start,fun origin lse dev =>
      ⟨trajectory origin lse dev lead extra,simulation origin lse dev edge extra,Flat.commitEq safe table extra⟩⟩⟩
  have fired : Body.effect .sail (layout table extra u) = some e := by
    rw [Body.effects .sail edge,record]
  rw [Body.effect,show (layout table extra u).pc = u.1.pc by rfl,Flat.fetched (located edge)] at fired
  simp only [Body.dispatch,asked,act,Body.verifiedEq,bind,Option.bind_some] at fired
  exact exactCalls act found fired

theorem retail :
    RetailResult.Checked sourceRows (RetailResult.result sourceRows) ∧
    ∃ t : Machine, t.1.pc = 0x340000000 ∧ ∀ origin lse dev extra,
      advance origin lse dev 20069979 (boot extra) = some (layout table extra t) ∧
      (∀ a, ¬ reserved a → (layout table extra t).bytes a = (boot extra).bytes a) ∧
      ∀ i : Fin 96, (layout table extra t).bytes (SailEntry.destination+i.val) =
        some (RetailResult.byteAt
          (BlockedChain.publish (RetailResult.result sourceRows).outcome.totals) i.val).toNat := by
  obtain ⟨checked,t,pc,all⟩ := Flat.retail
  obtain ⟨u,ok,_⟩ := Option.map_eq_some_iff.mp (RetailTrajectory.agreement .sail).2
  refine ⟨checked,t,pc,?_⟩
  intro origin lse dev extra
  obtain ⟨ran,frame,out⟩ := all origin extra
  have same : layout table extra u = layout table extra t :=
    Option.some.inj ((Flat.trajectory origin ok extra).symm.trans ran)
  exact ⟨(trajectory origin lse dev ok extra).trans (congrArg some same),frame,out⟩

#print axioms localStep
#print axioms simulation
#print axioms trajectory
#print axioms everyStep
#print axioms retail
end NiuePay.MemoryCalls
