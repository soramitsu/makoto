import WindowsServiceAnswer
import HostMixedEcho

/-! Specialize the whole-table proof to the decoded entry without
    assuming an admissibility witness, reply list or handoff. A request
    with no depth stops before its first instruction. -/
namespace Makoto.S1.WindowsSource.EchoLaunch
open Schema Raw.Full HostLive HostLive.StaticFlow.CellStep.Constructor
open HostLive.StaticFlow.CellStep Entry
set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {obs : Machine.Obs} {b : Raw.Budget}
    {a : HostBox.Request obs} {o : Heap.Oracle} {q : Node obs} {n k : Nat}
    {c z : Raw.Config Raw.Window} {s v : HostBox.Memory obs} {bs : List UInt8} {t : Store}
    {why : Raw.Full.Fault} {out : Dispatch.Result obs}

open Entry.Dispatch.Rules.Levels Raw.Full.Goal

variable {drivers : Coverage.Drivers}

def Started (bs : List UInt8) (p : Schema.Program) (a : HostBox.Request obs) :=
  p.entry = some 10 ∧ OnlyLimit (Dispatch.read bs a) ∧
  ∃ f c t, p.fns[10]? = some f ∧ Raw.beginAt Raw.machine p 10 = some c ∧
    Calls.prepare p f [] = some t ∧ Raw.Full.typed p f t = true ∧ c.ticks = 0 ∧
    if a.budget.depth = 0 then Dispatch.read bs a = .ordinary (.rejected .limit 0 0)
    else Front p a f c t (Dispatch.read bs a) ∧ Paid bs p a f c t (Dispatch.read bs a)

theorem readyAt (source : Coverage.Transcript.echo bs = some p)
    (valid : Coverage.Transcript.Certified bs p drivers) (id : a.fid = 10) (args : a.args = [])
    (depth : 0 < a.budget.depth) :
    ∃ f c t, Boot p a f c t ∧ OnlyLimit (Dispatch.read bs a) := by
  have active := (Coverage.Transcript.checked source).2.2
  obtain ⟨f,slot,_⟩ := (Option.any_eq_true ..).mp (Bool.and_eq_true_iff.mp active).2
  obtain ⟨_,params,pre,_,⟨body,code⟩,_⟩ := Coverage.Transcript.shape active slot
  obtain ⟨model,laws⟩ := valid.2.1
  letI : Meaning := model
  have legal : Static.Admissible p f [] := by constructor <;> simp [params]
  have req : Requires p f [] := by simp [Requires,Within,pre]
  have table := (valid.2.2 model laws).2 a.next
  obtain ⟨c,t,init,atRun⟩ := (table 10 f body slot code [] legal req a.input).1
    a.budget depth obs a.world a.fuel
  refine ⟨f,c,t,⟨depth,by rw [id]; exact slot,by rw [id]; exact init.control,
    by rw [args]; exact init.arguments⟩,?_⟩
  intro e site ticks hit
  have answer := atRun a.oracle a.tape
  have same : HostReserve.VC.actual
      ⟨10,[],a.budget,a.fuel,a.next,a.world,a.input⟩ a.oracle a.tape = a := by
    rw [← id,← args]
    rfl
  dsimp only at answer
  rw [same,hit] at answer
  exact answer.1

theorem beginAt (source : Coverage.Transcript.echo bs = some p)
    (valid : Coverage.Transcript.Certified bs p drivers) (id : a.fid = 10) (args : a.args = []) :
    Started bs p a := by
  obtain ⟨dec,_,frame⟩ := Coverage.Transcript.checked source
  have entry := of_decide_eq_true (Bool.and_eq_true_iff.mp frame).1
  by_cases zero : a.budget.depth = 0
  · let u := {a with budget := {a.budget with depth := 1}}
    obtain ⟨f,c,t,ready,_⟩ := readyAt (a := u) source valid id args (Nat.zero_lt_succ _)
    have hit : Dispatch.read bs a = .ordinary (.rejected .limit 0 0) := by
      simp only [Dispatch.read,EchoLock.decodeExact,dec,Dispatch.start,zero,ite_true]
    refine ⟨entry,?_,f,c,t,by rw [← id]; exact ready.2.1,
      by rw [← id]; exact ready.2.2.1,by rw [← args]; exact ready.2.2.2,
      (Calls.prepared ready.2.2.2).2.2.2.2.2,Transcript.startTick ready,by rw [if_pos zero];exact hit⟩
    intro e site ticks eq
    rw [hit] at eq
    cases eq
    rfl
  obtain ⟨f,c,t,ready,ok⟩ := readyAt source valid id args (Nat.pos_of_ne_zero zero)
  refine ⟨entry,ok,f,c,t,by rw [← id]; exact ready.2.1,by rw [← id]; exact ready.2.2.1,
    by rw [← args]; exact ready.2.2.2,(Calls.prepared ready.2.2.2).2.2.2.2.2,
    Transcript.startTick ready,?_⟩
  rw [if_neg zero]
  exact ⟨guarded dec ready ok,charged dec ready ok⟩

#print axioms readyAt
#print axioms beginAt
end Makoto.S1.WindowsSource.EchoLaunch
