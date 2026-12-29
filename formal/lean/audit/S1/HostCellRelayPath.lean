import HostCellRelayObserve

/-! Transport a checked ordinary run and both legs of the route
    from the published counter to the first copy. All control,
    store, host world, allocation and handle fields are preserved. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Relay.Entry.Suffix
open Schema Raw.Full Raw.Full.Goal Mutex.Accept
open Mutex (Start Table generic)
open Constructor Constructor.Entry
open Constructor.Entry.Transcript (agrees unused later)
open HostReserve.VC.Package.Echo.Parent (emptyObs inputsAt grant root)
open Nested.After.Minimum
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {b : Raw.Budget}
    {q t : Start} {rs : Race.Tape} {xs : List Nat}

theorem replay (ran : runPathAt b p f xs q = some t)
    (same : agrees rs (seen b p f xs q)) :
    runPathAt b p f xs (later q rs) = some (later t (unused rs (seen b p f xs q))) := by
  induction xs generalizing q rs with
  | nil => cases ran; rfl
  | cons i xs ih =>
    rw [runPathAt] at ran
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
      Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at ran
    obtain ⟨_,pre,ran⟩ := ran
    split at ran <;> try contradiction
    rename_i d did
    simp only [Option.bind_eq_some_iff,Calls.guarded] at ran
    obtain ⟨_,moved,_,held,next⟩ := ran
    rw [seen,did] at same ⊢
    obtain ⟨head,tail,splitLog⟩ := Transcript.pieces same
    have effect := change pre.1.2 did held.1.2 held.2 head
    rw [runPathAt,splitLog]
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
      Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq]
    refine ⟨(),pre,?_⟩
    rw [effect]
    simp only [Option.bind_eq_some_iff,Calls.guarded]
    exact ⟨(),moved,(),held,ih next tail⟩

def route (p : Schema.Program) (f : Func) (q header : Start) : Transcript.Log :=
  seen root.budget p f setupSites q ++ seen root.budget p f acceptSites header

variable {header launch : Start}

theorem legs (slot : p.fns[10]? = some f)
    (run : Mutex.Accept.ordinary p q = some (header,launch)) :
    agrees q.data.host.tape (route p f q header) ∧
    unused q.data.host.tape (route p f q header) = launch.data.host.tape ∧
    ∀ rs : Race.Tape, agrees rs (route p f q header) →
    Mutex.Accept.ordinary p (later q rs) = some
      (later header (unused rs (seen root.budget p f setupSites q)),
       later launch (unused rs (route p f q header))) := by
  simp only [Mutex.Accept.ordinary,slot,Option.bind_eq_bind,Option.bind_some,
    Option.bind_eq_some_iff,Calls.guarded,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at run
  obtain ⟨hdr,setup,_,start,dst,accept,_,finish,rfl,rfl⟩ := run
  obtain ⟨first,unusedFirst⟩ := recorded setup
  obtain ⟨last,unusedLast⟩ := recorded accept
  have all : agrees q.data.host.tape (route p f q hdr) :=
    Transcript.joinLog first (by rw [unusedFirst]; exact last)
  refine ⟨all,?_,?_⟩
  · exact (Transcript.pieces all).2.2.trans (by rw [unusedFirst,unusedLast])
  intro rs same
  obtain ⟨before,after,eq⟩ := Transcript.pieces same
  have left := replay setup before
  have right := replay accept after
  simp only [Mutex.Accept.ordinary,slot,Option.bind_eq_bind,Option.bind_some,
    Option.bind_eq_some_iff,Calls.guarded,Option.pure_def,Option.some.injEq,Prod.mk.injEq]
  refine ⟨_,left,(),start,_,right,(),finish,rfl,?_⟩
  rw [route,eq]

#print axioms replay
#print axioms legs
end Makoto.S1.HostLive.StaticFlow.CellStep.Relay.Entry.Suffix
