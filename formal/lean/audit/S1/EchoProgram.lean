import EchoTyped
import EchoStatsRows
import HostSendLoop
import HostPortTotal

/-! One canonical Echo program for the typed byte functions, the
    environment readers, the sender and the statistics obligations. -/
namespace Makoto.S1.HostLive.StaticFlow.EchoProgram
open Schema Raw Full Goal
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

structure Evidence (p : Schema.Program) : Prop where
  package : p.package = "echo"
  model : ∃ m, Follows p m
  typed : ∀ [m : Meaning], Follows p m → Subset.AllGoals p EchoSelection.slots.contains
  parse : EchoTyped.Parses p
  frame : EchoTyped.Frames p
  shift : EchoTyped.Shifts p
  tests : ∀ i ∈ EchoTestEntries.callers, EchoTestEntries.Entry p i
  ports : PortRows.Bundle p
  listen : PortRows.Entry p 8 .U16 ∧ PortRows.Total p 8 .U16
  limit : PortRows.Entry p 9 .U64 ∧ PortRows.Total p 9 .U64
  stats : EchoStats.Bundle p
  send : ∃ f code rows, SendRows.Certificate p 5 f code rows ∧
    (∀ [m : Meaning], @Wrapper.AllGoals m p (rows.mergeSort Obligation.before)) ∧
    ∀ base obs, @Repeat.Correct (HostQuestions.Fixed.extend p obs base)
      p 5 (Repeat.duration code + 1) obs

def verify (bs : List UInt8) :=
  EchoTyped.verify bs && PortRows.entriesBytes bs &&
    SendRows.loopBytes bs 5 SendRows.echo && EchoStats.verifyBytes bs

theorem checked {bs : List UInt8} (ok : verify bs = true) :
    ∃ p, (∀ q, Represents bs q ↔ q = p) ∧ Evidence p := by
  simp only [verify,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨typed,ports⟩,sender⟩,stats⟩ := ok
  obtain ⟨p,unique,package,model,goals,parse,frame,shift,tests⟩ := EchoTyped.certified typed
  obtain ⟨q,_,same,readers,_,_⟩ := PortRows.entriesChecked ports
  have equal := (unique q).mp ((same q).mpr rfl)
  subst q
  obtain ⟨r,id',_,listen,limit,first,second⟩ := PortRows.complete ports
  have equal := (unique r).mp ((id' r).mpr rfl)
  subst r
  obtain ⟨t,f,code,rows,same',proof,ordered,total⟩ := SendRows.certified sender
  have equal := (unique t).mp ((same' t).mpr rfl)
  subst t
  obtain ⟨s,_,agrees,counters⟩ := EchoStats.checked stats
  have equal := (unique s).mp ((agrees s).mpr rfl)
  subst s
  exact ⟨p,unique,package,model,@goals,parse,frame,shift,tests,readers,⟨listen,first⟩,⟨limit,second⟩,
    counters,⟨f,code,rows,proof,@ordered,total⟩⟩

#print axioms checked
end Makoto.S1.HostLive.StaticFlow.EchoProgram
