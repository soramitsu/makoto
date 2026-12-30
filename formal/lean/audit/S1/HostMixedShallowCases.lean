import HostMixedShallowIssued

/-! At depth two the original mixed dispatcher has no outstanding
    ordinary execution premise. Obtain the reference reader results
    and the zeroed Stats from the checked source for that very tape. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader
variable {p : Schema.Program} {obs : Machine.Obs} {f g : Schema.Func}
    {b u : Raw.Budget} {c z : Raw.Config Raw.Window}
    {s : Machine.Memory obs} {o : Heap.Oracle} {n k : Nat}
    {up : Calls.Nest.Parent} {m : Calls.State}
    {d : Machine.Change obs} {out : Machine.Nest.AnswerOf Raw.Window obs}

namespace Limit
variable {bs : List UInt8} {req : HostBox.Request obs} {r : Sample obs}

namespace Decision
open EchoParent (FailureSpans listenSite status)
open EchoReceive (putOther numberLive numberFree bitLive bitFree)
variable {x : Second obs} {s₀ : Store} {fd : Int} {i : Nat} {t : Schema.Ty}
    {v : Raw.Full.Value}
variable {q : Plan} {addr : Int} {cap : Nat}
variable {y : Trial obs}

namespace Shallow
open HostReserve.VC.Depth (boost)
variable {l t : HostBox.Memory obs} {a : HostBox.Change obs}
    {j : Constructor.Request} {rest : Driver obs}

def jobs (p : Schema.Program) (req : HostBox.Request obs) (d : Driver obs) : Prop :=
  ∀ r, Ran p (tall req) r → ∀ x, Parsed p r x →
    ∀ q addr cap, Context p (tall req) r x q addr cap → 0 ≤ descriptor x addr →
      ∀ y, Filled p r x y → Limit.cost r x + cost y < req.fuel →
        (position r x q y).ticks < req.budget.steps → permits p req r x q y = true →
        ∀ j, make p req.budget (startNode req r x q addr y) = some j →
          Offset.Alone.Safe (machine p req.budget req.oracle d)
            (.running (table p req.budget (startNode req r x q addr y) j))

theorem two (source : echo bs = some p) (ok : checked p = true)
    (id : req.fid = 10) (args : req.args = []) (depth : req.budget.depth = 2)
    (d : Driver obs) : Runtime p req d (Dispatch.read bs req) ↔ jobs p req d := by
  constructor
  · intro safe r _ x _ q addr cap h yes y filled
    exact (positive source ok id args depth h yes filled d).mp safe
  intro safe
  obtain ⟨stats,basic,ready⟩ := required (facts ok).1
  have test := (Bool.and_eq_true_iff.mp ready).1
  have first := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp test).1).1).1
  have room : 3 ≤ (tall req).budget.depth := by change 3 ≤ req.budget.depth+1;omega
  obtain ⟨r,ran⟩ := Reader.total source first room
  obtain ⟨x,parsed⟩ := Limit.total source test ran
  obtain ⟨q,addr,cap,h⟩ := witnesses ran parsed basic
  by_cases no : descriptor x addr < 0
  · exact exit source ok id args depth h no d
  have yes : 0 ≤ descriptor x addr := by omega
  obtain ⟨_,seen,_⟩ := Transcript.checked source
  obtain ⟨_,_,_,⟨model,_⟩,_⟩ := HostReserve.VC.Package.Echo.inspected seen
  letI : Meaning := model
  obtain ⟨y,filled⟩ := construct ran x stats
  exact (positive source ok id args depth h yes filled d).mpr
    (safe r ran x parsed q addr cap h yes y filled)

def tasks (p : Schema.Program) (req : HostBox.Request obs) (d : Driver obs) : Prop :=
  if req.budget.depth = 2 then jobs p req d
  else ∀ r, Ran p req r → ∀ x, Parsed p r x → Decision.jobs p req d r x

theorem active (source : echo bs = some p) (ok : checked p = true)
    (id : req.fid = 10) (args : req.args = []) (depth : 1 < req.budget.depth)
    (d : Driver obs) : Runtime p req d (Dispatch.read bs req) ↔ tasks p req d := by
  unfold tasks
  split
  · rename_i small
    exact two source ok id args small d
  exact deep source (facts ok).1 id args (by omega) d

#print axioms two
#print axioms active
end Shallow
end Decision
end Limit
end Reader
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
