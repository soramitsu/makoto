import HostTypedCarrierOriginal
import HostTypedRelease

/-! Inspect public propositions and internal call laws. No goal is
    dropped because of its proof route, hypotheses or binder types. -/
namespace Makoto.S1.Raw.Full.Goal.Carriers
open Schema
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {n : Nat} {xs : List Var} {v : Var} {ρ : Valuation} {d : Image}
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows
open Ukehi Discharged

def rows (t : Packet) : List Claim := published t ++ (extra t).map Claim.obligation

def variables : Claim → List Var
  | .obligation g => g.binders
  | .example _ => []

def audit (p : Schema.Program) (n : Nat) (t : Packet) :=
  (rows t).all fun g => accepted p n (variables g)

def check (bs : List UInt8) (n : Nat) : Option (Schema.Program × Packet) := do
  let p ← Raw.decodeAll bs
  let t ← generate p
  guard (audit p n t)
  return (p,t)

def Supplied (p : Schema.Program) (xs : List Var) : Prop :=
  (∃ ρ, Admits p xs ρ) ∧
  (∀ v ∈ xs, ∀ d, Fit p false (SpecQuestions.binder v).ty d →
    ∃ ρ, Admits p xs ρ ∧ ρ v.name = d) ∧
  ((∃ ρ, Original p xs ρ) ↔ ¬HasSeq xs)

theorem supplies (ok : accepted p n xs = true) : Supplied p xs :=
  ⟨⟨_,inhabited ok⟩,fun x _ y => every ok x y,originalIff ok⟩

variable {bs : List UInt8} {t : Packet}

theorem inspected (ok : check bs n = some (p,t)) :
    Raw.decodeAll bs = some p ∧ generate p = some t ∧
    (∀ c ∈ published t, Supplied p (variables c)) ∧
    ∀ g ∈ extra t, Supplied p g.binders := by
  simp only [check,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Prod.mk.injEq,Static.guarded] at ok
  obtain ⟨_,read,_,gen,_,seen,rfl,rfl⟩ := ok
  have all := List.all_eq_true.mp seen
  refine ⟨read,gen,fun c mem => supplies (all c (List.mem_append_left _ mem)),?_⟩
  intro g mem
  exact supplies (all (.obligation g) (List.mem_append_right _ (List.mem_map_of_mem mem)))

#print axioms supplies
#print axioms inspected
end Makoto.S1.Raw.Full.Goal.Carriers

namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open Mutex.Accept.Continuous
namespace Passage.Frontier.ListenerSteps.Balance
open Offset ServiceRows ServiceRows.Discharged.Binding QuestionText
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open Generated
open NativeProof EvidenceReplay Ukehi
open Makoto.S1.Cooperative Makoto.S1.Cooperative.Network

namespace WindowsPair
variable {bs xf yf prelude : Bytes} {xs ys : List Bytes} {p : Schema.Program}
    {depth budget slice n fid : Nat} {t : Packet} {ids : List Nat} {x y : Ofuda.Files.Ledger}

theorem releaseCarriers {q : Schema.Program} {u : Packet} {k : Nat}
    (ok : release bs xf xs yf ys prelude depth budget slice n = some (p,t,ids,x,y,fid))
    (run : Carriers.check bs k = some (q,u)) :
    q = p ∧ u = t ∧
    (∀ c ∈ Discharged.published t, Carriers.Supplied p (Carriers.variables c)) ∧
    ∀ g ∈ Discharged.extra t, Carriers.Supplied p g.binders := by
  obtain ⟨same,_,_,_,_,_,_,_,_,gen,_⟩ := releaseSource ok
  obtain ⟨read,made,all⟩ := Carriers.inspected run
  cases (same q).mp (Raw.represents read)
  cases Option.some.inj (gen.symm.trans made)
  exact ⟨rfl,rfl,all⟩

#print axioms releaseCarriers
end WindowsPair
end Passage.Frontier.ListenerSteps.Balance
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
