import HostTypedMeaningVisit
import HostTypedRelease

/-! Check the table directly from the canonical bytes. The paired
    theorem links agreement at each declared position to the text
    present in both definition blocks. -/
namespace Makoto.S1.Raw.Full.Goal.WindowsMeaning
open Schema
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

def check (bs : List UInt8) : Option (Schema.Program × Table) := do
  let p ← Raw.decodeAll bs
  let t ← select p
  guard (t ≠ .total ∨ p.fns.any visit = true)
  return (p,t)

variable {p : Schema.Program} {t : Table} {bs : List UInt8}

def PublicTotal (p : Schema.Program) : Prop :=
  ∃ f ∈ p.fns, visit f = true ∧ ∀ m, Follows p m → ∀ args,
    Static.Admissible p f args → @Requires m p f args →
      ∃ xs i, inputs args 0 = row xs ∧ inputs args 1 = .int i ∧ Inside xs i ∧ xs ≠ [] ∧
        ∀ out v, @Post m p f (inputs args) out v → image v = .int (guardedTotal xs i)

theorem inspected (ok : check bs = some (p,t)) :
    Raw.decodeAll bs = some p ∧ accepts p t = true ∧
    (∃ m, Follows p m) ∧ (t = .total → PublicTotal p) := by
  simp only [check,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨_,input,_,route,_,checkedVisit,rfl,rfl⟩ := ok
  have valid := selected route
  refine ⟨input,valid,existsModel valid,?_⟩
  rintro rfl
  have found := checkedVisit.resolve_left (fun h => h rfl)
  obtain ⟨f,mem,yes⟩ := List.any_eq_true.mp found
  exact ⟨f,mem,yes,fun _ law _ => visitResult valid law yes⟩

#print axioms inspected
end Makoto.S1.Raw.Full.Goal.WindowsMeaning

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
open NativeProof EvidenceReplay Ukehi CoreVC.Native
open Makoto.S1.Cooperative Makoto.S1.Cooperative.Network

namespace WindowsPair
variable {bs xf yf prelude : Bytes} {xs ys : List Bytes} {p : Schema.Program}
    {depth budget slice n fid : Nat} {t : Packet} {ids : List Nat} {x y : Ofuda.Files.Ledger}

open Raw.Full.Goal.WindowsMeaning

theorem releaseMeaning {q : Schema.Program} {r : Table}
    (ok : release bs xf xs yf ys prelude depth budget slice n = some (p,t,ids,x,y,fid))
    (run : WindowsMeaning.check bs = some (q,r)) :
    q = p ∧ (∃ m, Raw.Full.Goal.Follows p m) ∧ (r = .total → PublicTotal p) ∧
    ∃ bytes, Ofuda.Definitions.Complete p bytes ∧
      SHA256.tagged "definitions" bytes = some x.definitions ∧
      SHA256.tagged "definitions" bytes = some y.definitions ∧
      ∀ i g, p.specFns[i]? = some g →
        ∃ text, Ofuda.Definitions.specDecl p g = some text ∧
          ∀ m, Raw.Full.Goal.Follows p m → ∀ args, Domain r i args →
            @Meaning.value m i args = @Meaning.value (interpretation p r) i args ∧
            (@Meaning.truth m i args ↔ @Meaning.truth (interpretation p r) i args) := by
  obtain ⟨same,_,_,bound,_⟩ := releaseSource ok
  obtain ⟨read,pass,model,seen⟩ := WindowsMeaning.inspected run
  have eq := (same q).mp (Raw.represents read)
  subst q
  obtain ⟨bytes,_,whole,left,right⟩ := bound.generated
  refine ⟨rfl,model,seen,bytes,whole,left,right,?_⟩
  intro i g idx
  obtain ⟨text,written⟩ := whole.declaration idx
  exact ⟨text,written,fun _ law args => WindowsMeaning.agrees pass law i args
    (List.getElem?_eq_some_iff.mp idx).choose⟩

#print axioms releaseMeaning
end WindowsPair
end Passage.Frontier.ListenerSteps.Balance
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
