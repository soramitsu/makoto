import HostProjectedCursorResponses

/-! Every ordinary row in the regenerated packet now has the
    two cursor executions under the same guarded caller conditions.
    The task slots remain identified by the separate scheduler list. -/
namespace Makoto.S1.HostReserve.Projected.OrdinaryBodies.Dual
open Schema Raw Raw.Full Cooperative.Network
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {obs : HostLive.Machine.Obs} {p : Schema.Program} {f : Func}
    {a : HostBox.Request obs} {out : Answer Raw.Window (HostBox.Memory obs) Full.Value}

open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows
open Goal.WindowsMeaning
variable {bytes : List UInt8} {t : Packet} {ids : List Nat} {fid : Nat} {table : Table}

def Correct (bytes : List UInt8) (p : Schema.Program) (t : Packet) (ids : List Nat)
    (table : Table) :=
  ∃ m, Transports p table m ∧ All bytes p t ids table m ∧
    ∀ (i : Nat) f, (f,i) ∈ ordinary p ids → ∀ args,
      Static.Admissible p f args → Goal.Within p f args →
      Exposed.Pass p (interpretation p table) (Specifications.Bounds.before args) f.requires →
      @Responses m bytes p table i f args

theorem package (ok : AllPosts.Judgment bytes p t ids fid table) :
    Raw.decodeAll bytes = some p ∧ (∀ q, Raw.Represents bytes q ↔ q = p) ∧
    p.entry = some fid ∧ generate p = some t ∧ Correct bytes p t ids table := by
  obtain ⟨read,same,root,generated,_,edge,m,rules,every⟩ := packageOfJudgment ok
  refine ⟨read,same,root,generated,m,rules,every,?_⟩
  intro i g slot args good short pass
  obtain ⟨idx,present,free⟩ := member.mp slot
  obtain ⟨code,has⟩ := Option.isSome_iff_exists.mp present
  have inputs := (edge i g code args idx has good short).1.mpr pass
  have route := (every i g code idx has).2.resolve_left fun hit => free hit.1
  rcases route.2 args good short with ⟨no,_⟩ | ⟨_,_,_,_,runs⟩
  · exact (no inputs).elim
  exact responses idx runs

theorem verified (ok : AllPosts.verify bytes = some (p,t,ids,fid,table)) :
    Correct bytes p t ids table :=
  (package (AllPosts.judgment ok)).2.2.2.2

#print axioms package
#print axioms verified
end Makoto.S1.HostReserve.Projected.OrdinaryBodies.Dual
