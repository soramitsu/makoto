import HostMixedProfiles

/-! A checked setup can be taken at any cursor, fuel, host tape,
    world or input byte stream. Separate these cases from every other
    request. No alternate allocation oracle follows from the selected oracle. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 8192


namespace Startup.Profiles
open HostReserve.VC.Package.Echo.Parent (emptyObs)
variable {pick : Policy} {p : Schema.Program} {f : Func} {bs : List UInt8} {drivers : Drivers}
    {mode : Service} {worker : Raw.Budget} {minimum n : Nat} {a : HostReserve.VC.Input}
    {tape : Machine.Tape emptyObs} {s : Clock.Setup} {M : Meaning}

inductive Captured (pick : Policy) (bs : List UInt8) (p : Schema.Program) :
    ∀ (obs : Machine.Obs), HostReserve.VC.Input → Machine.Tape obs → Heap.Oracle → Prop where
  | setup {a : HostReserve.VC.Input} {tape : Machine.Tape emptyObs} {s : Clock.Setup}
      (seen : Clock.setup bs (actual a (selected pick a) tape) = some (p,s)) :
      Captured pick bs p emptyObs a tape (selected pick a)

def Service.clear (mode : Service) (p : Schema.Program) (a : HostBox.Request emptyObs)
    (s : Clock.Setup) (minimum : Nat) (worker : Raw.Budget) : Prop :=
  match mode with
  | .fixed => Clock.NoFaultFrom p a s minimum worker
  | .renewable extra => Clock.Clear p a s minimum (extra+1) worker

theorem criteria [Meaning] {req : HostBox.Request emptyObs}
    (h : Clock.Ready bs p req s)
    (valid : Package.Echo.Entrants.check p = true) (slot : p.fns[10]? = some f)
    (out : f.ensures = []) (room : 57 ≤ minimum) :
    (∀ n, Coverage.Result p (recap req n) f (mode.driver p req n minimum worker) true
        (Dispatch.read bs (recap req n))) ↔ mode.clear p req s minimum worker := by
  cases mode with
  | fixed => exact h.ceiling valid slot out room
  | renewable extra => exact h.uniform valid slot out room (Nat.zero_lt_succ extra)

def ReportsClear (pick : Policy) (bs : List UInt8) (p : Schema.Program) (minimum : Nat) (worker : Raw.Budget) (mode : Service) : Prop :=
  ∀ a, caller a → ∀ tape s, Clock.setup bs (actual a (selected pick a) tape) = some (p,s) →
    mode.clear p (actual a (selected pick a) tape) s minimum worker

def Other (pick : Policy) (bs : List UInt8) (p : Schema.Program) (drivers : Drivers) : Prop :=
  ∀ a, Awake a → ∀ obs rs o, ¬ Before bs p obs a rs → ¬ Captured pick bs p obs a rs o →
    let req := actual a o rs
    Runtime p req (drivers obs a) (Dispatch.read bs req)

theorem reports (ok : echo bs = some p)
    (valid : Package.Echo.Entrants.check p = true) (room : 57 ≤ minimum)
    (use : Uses pick p drivers minimum worker mode) (cert : Certified bs p drivers) :
    ReportsClear pick bs p minimum worker mode := by
  obtain ⟨m,eqs⟩ := cert.2.1
  letI : Meaning := m
  have entry := (checked ok).2.2
  intro a parent rs s seen
  have setup := Clock.ready seen
  obtain ⟨f,_,_,slot,_⟩ := setup.selected
  obtain ⟨_,_,_,out,_⟩ := shape entry slot
  apply (criteria setup valid slot out room).mp
  exact fun n => allClocks entry slot (cert.2.2 m eqs).2 parent setup.depth use n rs

theorem others (ok : echo bs = some p) (ready : check p = true)
    (cert : Certified bs p drivers) : Other pick bs p drivers := by
  obtain ⟨m,eqs⟩ := cert.2.1
  obtain ⟨dec,_,entry⟩ := checked ok
  intro a active obs rs o _ _
  cases slot : p.fns[10]? with
  | none => simp [entryShape,slot] at entry
  | some f =>
    obtain ⟨_,_,_,out,_⟩ := shape entry slot
    exact (dispatch (M := m) dec ready slot out active (drivers obs a)).mp
      (requests entry (cert.2.2 m eqs).2 f slot a active obs rs o)

theorem packet (seen : Clock.setup bs (actual a (selected pick a) tape) = some (p,s))
    (valid : Package.Echo.Entrants.check p = true) (room : 57 ≤ minimum)
    (use : Uses pick p drivers minimum worker mode) (entry : caller a)
    (clear : ReportsClear pick bs p minimum worker mode) (slot : p.fns[10]? = some f) (out : f.ensures = []) :
    let req := actual a (selected pick a) tape
    @Coverage.Result emptyObs M p req f (drivers emptyObs a) true (Dispatch.read bs req) := by
  letI : Meaning := M
  have setup := Clock.ready seen
  rw [chosen use entry setup.depth tape]
  exact (criteria setup valid slot out room).mpr (clear a entry tape s seen) a.budget.steps

theorem certificate (ok : echo bs = some p) (ready : check p = true)
    (valid : Package.Echo.Entrants.check p = true) (room : 57 ≤ minimum)
    (use : Uses pick p drivers minimum worker mode) :
    Certified bs p drivers ↔ ReportsClear pick bs p minimum worker mode ∧ Other pick bs p drivers := by
  constructor
  · exact fun cert => ⟨reports ok valid room use cert,others ok ready cert⟩
  · rintro ⟨clear,rest⟩
    refine sufficient ok ready ?_
    intro m eqs f slot a active obs rs o
    obtain ⟨dec,_,entry⟩ := checked ok
    obtain ⟨_,_,_,out,_⟩ := shape entry slot
    by_cases closed : Captured pick bs p obs a rs o
    · cases closed with
      | setup seen =>
        exact packet seen valid room use ⟨active.1,active.2.1⟩ clear slot out
    · apply (dispatch dec ready slot out active (drivers obs a)).mpr
      by_cases early : Before bs p obs a rs
      · exact returned early o _
      · exact rest a active obs rs o early closed

#print axioms criteria
#print axioms reports
#print axioms others
#print axioms packet
#print axioms certificate
end Startup.Profiles
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
