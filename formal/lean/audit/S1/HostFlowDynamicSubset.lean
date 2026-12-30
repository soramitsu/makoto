import HostFlowDynamicMixed

/-! Recover ordinary execution from the generated rules-two table.
    The selections may overlap. Each one must keep all of its callees
    and preserve the original goal rows. Projection back to the source
    program uses the checked subset theorem. -/
namespace Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split
open Schema Raw Full Raw.Full.Goal
open HostReserve.VC.Package (slot slotIff)
open CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage (Drivers)
open Coverage.Transcript (Row)
open Coverage.Transcript.ServiceRows
set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 8192

abbrev Parts := List (List Nat)

def valid (p : Schema.Program) (parts : Parts) : Bool :=
  Machine.VC.NoHostBodies p && HostReserve.Bridge.declarations p &&
    parts.all fun ids => Subset.check p ids.contains

def member (parts : Parts) (i : Nat) := parts.any fun ids => ids.contains i

/-- The ordinary value grammar has no initialized shared handle.
    This only excludes ordinary entry. A handoff needs its own proof. -/
def shared (p : Schema.Program) (i : Nat) : Bool :=
  p.fns[i]?.any fun f =>
    f.body.isSome && (List.range f.params.length).any fun j =>
      f.locals[j]?.any fun d => match d.ty with | .Shared _ => true | _ => false

variable {p : Schema.Program} {parts : Parts} {i next : Nat} {drivers : Drivers} {t : Packet}

theorem excluded (ok : shared p i = true) : HostReserve.VC.Package.Echo.NoEntry p i := by
  simp only [shared,Option.any_eq_true,Bool.and_eq_true,Option.isSome_iff_exists,
    List.any_eq_true,List.mem_range] at ok
  obtain ⟨f,index,⟨code,body⟩,j,room,d,localAt,yes⟩ := ok
  refine ⟨f,code,index,body,fun args good => ?_⟩
  have len : j < args.length := good.count.symm ▸ room
  obtain ⟨v,atArg⟩ := show ∃ v, args[j]? = some v from ⟨_,List.getElem?_eq_getElem len⟩
  have typed := Static.fitsHas (good.typed j v d atArg localAt)
  cases kind : d.ty <;> try simp [kind] at yes
  rw [kind] at typed
  cases typed with
  | gap bad => contradiction

variable [Meaning]

/-- Ordinary obligations are the original rows selected by the host
    generator's priority rule, even in a program with host effects. -/
theorem original (ordered : Ordered p t) (keep : Nat → Bool) : Subset.AllGoals p keep := by
  intro i _ f gs idx present gen
  obtain ⟨_,_,picked,proof⟩ := ordered.atBody idx present
  simp only [EchoProgram.picked,HostQuestions.retains p f gen,Option.some.injEq] at picked
  cases picked
  exact proof

theorem ordinary (ordered : Ordered p t) (ready : valid p parts = true)
    (inside : member parts i = true) :
    slot HostReserve.VC.Bound.verified p next i := by
  obtain ⟨pair,checks⟩ := Bool.and_eq_true_iff.mp ready
  obtain ⟨decl,heap⟩ := Bool.and_eq_true_iff.mp pair
  obtain ⟨ids,here,yes⟩ := List.any_eq_true.mp inside
  exact slotIff.mp (HostReserve.VC.Package.subsetSlot
    (List.all_eq_true.mp checks ids here) (original ordered _) decl heap yes)

def openAt (p : Schema.Program) (parts : Parts) (i : Nat) :=
  !member parts i && !shared p i

/-- This dichotomy concerns entry under the source preconditions.
    An uninhabited argument list does not give an executing worker. -/
theorem closed (ordered : Ordered p t) (ready : valid p parts = true)
    (done : openAt p parts i = false) :
    slot HostReserve.VC.Bound.verified p next i := by
  cases inside : member parts i
  · have unavailable : shared p i = true := by simpa [openAt,inside] using done
    obtain ⟨f,_,idx,_,none⟩ := excluded unavailable
    intro g code hit _ args good
    rw [idx] at hit
    cases hit
    exact (none args good).elim
  exact ordinary ordered ready inside

theorem row (ordered : Ordered p t) (ready : valid p parts = true)
    (done : openAt p parts i = false) :
    Row p next drivers i :=
  Coverage.Transcript.ordinary (closed ordered ready done)

#print axioms excluded
#print axioms original
#print axioms ordinary
#print axioms closed
#print axioms row
end Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split
