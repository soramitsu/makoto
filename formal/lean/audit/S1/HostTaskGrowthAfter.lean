import HostTaskGrowthCut

/-! Check the old and new cut on the same second reply. The new
    endpoint must be the real deadline. The raw spent test and the
    caller tick are checked independently. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Growth
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat} {edge : Link}
    {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}


open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
open Coverage (replayed)
variable {yes allow : Bool} {q v u : Mutex.Start} {r t : Mutex.Table} {act : Mutex.Act}

def audit (p : Schema.Program) (r : Mutex.Table) (yes allow : Bool) : Bool :=
  match Coverage.execute (current p) (.running r) (more yes allow) with
  | some (.running t) =>
    match t.tasks.read 1 with
    | some (.live 10 v) =>
      v.ctrl.ticks == endAt yes && spent Raw.machine allowance v.ctrl == !yes &&
      (t.tasks.read (firstFree yes)).isSome == allow &&
      match (current p).dispatch v with
      | .fault .limit => (finish p v).any fun u =>
        spent Raw.machine allowance u.ctrl && u.ctrl.ticks == 88
      | _ => false
    | _ => false
  | _ => false

structure Paid (p : Schema.Program) (q : Mutex.Start) (yes allow : Bool) : Prop where
  saved : ∃ r t v u, Shared p q r ∧
    Tasks.Reachable (current p) (.running r) (.running t) ∧
    t.tasks.read 1 = some (.live 10 v) ∧ v.ctrl.ticks = endAt yes ∧
    spent Raw.machine allowance v.ctrl = !yes ∧
    (t.tasks.read (firstFree yes)).isSome = allow ∧
    (current p).dispatch v = .fault .limit ∧ Window p t v u

theorem paid (priorRun : Shared p q r) (ok : audit p r yes allow = true) :
    Paid p q yes allow := by
  unfold audit at ok
  split at ok <;> try contradiction
  rename_i t ran
  split at ok <;> try contradiction
  rename_i v live
  simp only [Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨tick,spentAt⟩,allocated⟩,ok⟩ := ok
  split at ok <;> try contradiction
  rename_i old
  obtain ⟨u,ranTo,done⟩ := (Option.any_eq_true ..).mp ok
  obtain ⟨held,count⟩ := Bool.and_eq_true_iff.mp done
  exact ⟨r,t,v,u,priorRun,replayed ran .refl,live,tick,spentAt,allocated,old,
    window old live ranTo held (beq_iff_eq.mp count)⟩

def check (p : Schema.Program) (q : Mutex.Start) (yes : Bool) : Bool :=
  (common p q yes).any fun r => audit p r yes false && audit p r yes true

theorem bothPaid (ok : check p q yes = true) : ∀ allow, Paid p q yes allow := by
  obtain ⟨r,hit,good⟩ := (Option.any_eq_true ..).mp ok
  obtain ⟨no,granted⟩ := Bool.and_eq_true_iff.mp good
  intro allow
  cases allow
  · exact paid (shared hit) no
  · exact paid (shared hit) granted

def full (bs : List UInt8) : Option Schema.Program := do
  let p ← EchoLock.decode bs
  guard (p.package == "echo" && p.entry == some 10)
  let .handoff q := Dispatch.start p input | none
  guard (check p q false && check p q true)
  return p

theorem allPaid (ok : full bs = some p) :
    (∀ u, Raw.Represents bs u ↔ u = p) ∧
    ∃ q f c s, Dispatch.read bs input = .handoff q ∧ Opening p input q f c s ∧
      ∀ yes allow, Paid p q yes allow := by
  simp only [full,EchoLock.decodeExact,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Calls.guarded,Bool.and_eq_true] at ok
  obtain ⟨prog,dec,_,_,ok⟩ := ok
  split at ok <;> try contradiction
  rename_i q seen
  simp only [Option.bind_eq_some_iff,Calls.guarded,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,⟨deny,yes⟩,rfl⟩ := ok
  obtain ⟨f,c,s,start⟩ := Dispatch.handoff.mp seen
  have read : Dispatch.read bs input = .handoff q := by
    simp only [Dispatch.read,EchoLock.decodeExact,dec,seen]
  exact ⟨Raw.uniqueAt dec,q,f,c,s,read,start,fun b => by
    cases b; exact bothPaid deny; exact bothPaid yes⟩


#print axioms paid
#print axioms bothPaid
#print axioms allPaid
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Growth
