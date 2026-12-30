import HostTaskRoundRun

/-! Run the selected rounds from the decoded entry. A successful
    replay fixes the worker domain and the exact parent tick and host
    history length. The request may choose its own host tape. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Rounds
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat} {edge : Link}
    {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}


open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
open Tasks.Selection (fork readCell readCell_iff)
open Cycle (Stamp)
variable {m : Mutex.Machine} {r t u : Mutex.Table} {yes charge : Bool}
    {q w : Mutex.Start} {s : Stamp} {misses : Nat}

variable {ds : Schedule} {a : HostBox.Request emptyObs}

def tailDriver (p : Schema.Program) (a : HostBox.Request emptyObs) :=
  Echo.choices p (Growth.connected p (Cycle.driver p a.oracle a.budget root.budget))

abbrev fullDriver (p : Schema.Program) (a : HostBox.Request emptyObs) :=
  machine p a.budget a.oracle (tailDriver p a)

def series (p : Schema.Program) (a : HostBox.Request emptyObs) (ds : Schedule) :
    Option Mutex.Table := do
  guard (a.fid == 10)
  let .handoff q := Dispatch.start p a | none
  let m := fullDriver p a
  let some (.running r) := Coverage.execute m (Tasks.initial 10 q)
    (List.replicate 7 (1,false)) | none
  play m r ⟨0,0,0⟩ ds

def release (bs : List UInt8) (a : HostBox.Request emptyObs) (ds : Schedule) :
    Option (Schema.Program × Mutex.Table) := do
  let p ← EchoLock.decode bs
  guard (p.package == "echo" && p.entry == some 10)
  return (p,← series p a ds)

structure Run (p : Schema.Program) (a : HostBox.Request emptyObs)
    (ds : Schedule) (t : Mutex.Table) : Prop where
  entry : ∃ q f c store r, Opening p a q f c store ∧
    Tasks.Reachable (fullDriver p a) (Tasks.initial a.fid q) (.running r) ∧
    Trace (fullDriver p a) r ⟨0,0,0⟩ ds t

theorem ran (ok : series p a ds = some t) : Run p a ds t := by
  simp only [series,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,beq_iff_eq] at ok
  obtain ⟨_,id,ok⟩ := ok
  split at ok <;> try contradiction
  rename_i q enter
  split at ok <;> try contradiction
  rename_i r reached
  obtain ⟨g,c,s,opening⟩ := Dispatch.handoff.mp enter
  refine ⟨q,g,c,s,r,opening,?_,played ok⟩
  rw [id]
  exact Coverage.replayed reached .refl

theorem Run.inventory (h : Run p a ds t) :
    t.tasks.next = 2 + grants ds ∧
    (∀ i, 2 ≤ i → ((∃ c, t.tasks.read i = some (.live 14 c)) ↔ i < 2 + grants ds)) ∧
    (∀ i, 2 + grants ds ≤ i → t.tasks.read i = none) ∧
    synchronized t (ending ⟨0,0,0⟩ ds) = true := by
  obtain ⟨z,f,c,s,r,_,setup,trace⟩ := h.entry
  obtain ⟨first,last,steps,num⟩ := trace.endpoints
  have initial : r.tasks.next = 2 := (agrees first).2.1
  rw [initial] at num
  have valid : t.tasks.Valid (fun _ _ => True) :=
    Tasks.Selection.Terminal.Search.bounded (Growth.append setup steps)
  refine ⟨num,?_,?_,last⟩
  · intro i low
    rw [← num]
    exact ⟨fun ⟨_,live⟩ => (valid.2 _ _ live).1.2,
      fun hi => trace.created i (by omega) hi⟩
  · intro i out
    cases lookup : t.tasks.read i with
    | none => rfl
    | some v =>
      have lt := (valid.2 _ _ lookup).1.2
      omega

theorem complete (ok : release bs a ds = some (p,t)) :
    (∀ u, Raw.Represents bs u ↔ u = p) ∧ Run p a ds t ∧
    ∃ q f c st, Dispatch.read bs a = .handoff q ∧ Opening p a q f c st ∧
      Reach p f a (tailDriver p a) (origin a f c st) (.jobs (.running t)) := by
  simp only [release,EchoLock.decodeExact,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Calls.guarded,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨_,dec,_,_,_,done,rfl,rfl⟩ := ok
  have run := ran done
  obtain ⟨z,g,c,s,r,start,setup,trace⟩ := run.entry
  exact ⟨Raw.uniqueAt dec,run,z,g,c,s,by
    simp only [Dispatch.read,EchoLock.decodeExact,dec,Dispatch.handoff.mpr ⟨g,c,s,start⟩],
    start,start.runs (Growth.append setup trace.endpoints.2.2.1)⟩


#print axioms ran
#print axioms Run.inventory
#print axioms complete
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Rounds
