import HostTypedMeaningRules
import HostTypedMeaningWindows

/-! Check the same packet, with no skipped internal duties, and transfer
    every published proposition to the guarded interpretation. The
    interpretation need not satisfy the unrestricted equation off domain. -/
namespace Makoto.S1.Raw.Full.Goal.WindowsMeaning.Transfer
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open Ukehi Discharged

def reviewClaim : Claim → Bool
  | .obligation g => check g
  | .example a => review [] 512 [] a

def pass (bs : List UInt8) : Option (Schema.Program × Packet) := do
  let (p,r) ← WindowsMeaning.check bs
  guard (r = .total)
  let t ← generate p
  guard ((published t).all reviewClaim && (extra t).isEmpty)
  return (p,t)

variable {p : Schema.Program} {t : Packet} {bs : List UInt8}

theorem passed (ok : pass bs = some (p,t)) :
    WindowsMeaning.check bs = some (p,.total) ∧ generate p = some t ∧
    (∀ c ∈ published t, reviewClaim c = true) ∧ extra t = [] := by
  simp only [pass,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,
    Static.guarded,Option.pure_def,Option.some.injEq,Prod.mk.injEq,
    Bool.and_eq_true,List.all_eq_true,List.isEmpty_iff] at ok
  obtain ⟨_,_,input,_,rfl,_,made,_,⟨claims,noExtra⟩,rfl,rfl⟩ := ok
  exact ⟨input,made,claims,noExtra⟩

theorem restored (ok : pass bs = some (p,t)) (proofs : Generated.AllGoals p t) :
    @Ordered (guarded p) p t ∧
    ∀ g ∈ published t, @Claim.valid (guarded p) p g := by
  obtain ⟨read,made,claims,noExtra⟩ := passed ok
  obtain ⟨_,defs,⟨m,law⟩,_⟩ := WindowsMeaning.inspected read
  have all : ∀ g ∈ published t, @Claim.valid (guarded p) p g := by
    intro g mem
    have proof := proofs m law g mem
    have safe := claims g mem
    cases g with
    | obligation a => exact transfer defs law safe proof
    | «example» a => exact exampleTransfer defs law safe proof
  letI : Meaning := guarded p
  exact ⟨Discharged.restore made all (by simp [noExtra]),all⟩

#print axioms passed
#print axioms restored
end Makoto.S1.Raw.Full.Goal.WindowsMeaning.Transfer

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

theorem releaseGuarded {q : Schema.Program} {u : Packet}
    (ok : release bs xf xs yf ys prelude depth budget slice n = some (p,t,ids,x,y,fid))
    (run : Transfer.pass bs = some (q,u)) :
    q = p ∧ u = t ∧ @Ordered (Transfer.guarded p) p t ∧
    ∀ g ∈ Discharged.published t, @Ukehi.Claim.valid (Transfer.guarded p) p g := by
  obtain ⟨same,_,_,_,_,_,_,_,_,gen,proofs⟩ := releaseSource ok
  obtain ⟨read,made,_⟩ := Transfer.passed run
  have eq := (same q).mp (Raw.represents (WindowsMeaning.inspected read).1)
  subst q
  cases Option.some.inj (gen.symm.trans made)
  exact ⟨rfl,rfl,Transfer.restored run proofs⟩

#print axioms releaseGuarded
end WindowsPair
end Passage.Frontier.ListenerSteps.Balance
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
