import EchoPoolTerminal
import EchoParentRoute

/-! A concrete worker boundary immediately after accepting the only socket
    in a capacity-one service. The listener advances its count using the
    checked Core tick. Both cells are present, the parent is live and the
    next task identifier is fresh. This is a starting projection at the
    accepted socket, not a run from startup. -/
namespace Makoto.S1.HostLive.StaticFlow.Worker.Joint.Single
open Schema Raw Full Goal Capture Tasks Tasks.Rights
open EchoReceive (put)
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192

def cells : EchoParent.Cells := ⟨1,2,3,by decide⟩

def pool (fd : Int) : Joint.Pool :=
  ⟨Table.empty.push (.live 10 (start cells fd 1)),
   (Table.empty.push ⟨.mutex,2,tally 0 0⟩).push ⟨.atomic,cells.counterTag,EchoCounter.word 0⟩⟩

/-- The facts required for the initial task and cell tables only. -/
def seedSpec (fd : Int) : Tasks.Spec Node EchoLock.V where
  frame t q := t = 10 ∧ q = start cells fd 1
  result t v := t = 10 ∧ v = number 0 .U8
  cell t v := (t = 2 ∧ v = tally 0 0) ∨ (t = cells.counterTag ∧ v = EchoCounter.word 0)

theorem valid (fd : Int) : (pool fd).Valid (seedSpec fd) 10 := by
  constructor
  · exact (Table.valid_empty _).push ⟨fun _ => rfl,rfl,rfl⟩
  · exact ((Table.valid_empty _).push (.inl ⟨rfl,rfl⟩)).push (.inr ⟨rfl,rfl⟩)

private theorem rights {fd : Int} {i : TaskId} {x : Rights.Ticket}
    (h : Holds owns (pool fd) i x) :
    i = mainId ∧ (x = cells.mu.ticket ∨ x = cells.atom.ticket) := by
  obtain ⟨t,q,live,perm⟩ := h
  simp [pool,Table.empty,Table.push,Table.put] at live
  obtain ⟨idx,rfl,rfl⟩ := live
  exact ⟨idx,by
    simpa [owns,start,EchoParent.Cells.parent,HostSpawn.permits,SharedCells.rights] using perm⟩

theorem good (fd : Int) : Good owns (pool fd) := by
  constructor
  · intro i x h
    rcases (rights h).2 with rfl | rfl
    · exact ⟨tally 0 0,rfl⟩
    · exact ⟨EchoCounter.word 0,rfl⟩
  · intro i j x y a b _ _
    exact (rights a).1.trans (rights b).1.symm
  · refine ⟨id,?_⟩
    intro i j t h
    rcases (rights h).2 with e | e <;> cases e

def blank : Store := ⟨List.replicate 50 Full.empty,[],[]⟩

/-- The parent locals observed by the count update, fork and shutdown. -/
def accepted (listener fd : Int) : Store :=
  let s := put blank 3 (number 1 .U64)
  let s := put s 5 (number listener .I64)
  let s := put s 21 (number 1 .U64)
  let s := put s 22 (number 0 .U64)
  put s 27 (number fd .I64)

private theorem clean (listener fd : Int) : EchoParent.Clean (accepted listener fd) := by
  have h : EchoParent.Clean blank := by
    refine ⟨⟨by decide,?_⟩,by decide,rfl⟩
    intro i v found
    have mem : v ∈ List.replicate 50 Full.empty := List.mem_of_getElem? (i := i) found
    simp at mem
    subst v
    simp [Full.empty,Full.Value.owners,Full.Kind.owns]
  exact ((((h.write 3 (EchoReceive.numberFree ..)).write 5 (EchoReceive.numberFree ..)).write 21
    (EchoReceive.numberFree ..)).write 22 (EchoReceive.numberFree ..)).write 27 (EchoReceive.numberFree ..)

variable {p : Schema.Program} {f : Func} {fa : EchoParent.FailureSpans}
  {setup : EchoParent.SetupSpans} {sp : EchoParent.Spans}

theorem counted (entry : EchoParent.Site p f fa setup sp)
    (listener fd : Int) (lo : 0 ≤ listener) (fits : Data.inRange .I64 listener = true)
    (opened : 0 ≤ fd) (conn : Data.inRange .I64 fd = true) :
    ∃ up, EchoParent.Poll (accepted listener fd) listener 1 1 0 ∧
      EchoCounter.Accepted.tick f (accepted listener fd) = .ok up ∧
      EchoParent.Fork p cells fd 1 up ∧ EchoParent.Poll up listener (plus 0) 1 (plus 0) ∧
      Listener.Late up := by
  have ready : EchoParent.Poll (accepted listener fd) listener 1 1 0 :=
    ⟨clean listener fd,lo,fits,rfl,rfl,rfl,rfl,by decide,rfl⟩
  have slot : (accepted listener fd).locals[27]? = some (number fd .I64) := rfl
  obtain ⟨up,step,poll,socket,rest⟩ :=
    EchoParent.toFork (cap := 1) (n := 0) entry.count ready (Nat.zero_le _) slot
  have tail : up.locals[47]? = some Full.empty := rest 47 (by decide) (by decide) (by decide)
  have avail : up.locals[44]? = some Full.empty := rest 44 (by decide) (by decide) (by decide)
  have fork : EchoParent.Fork p cells fd 1 up :=
    ⟨socket,poll.parent,opened,conn,by decide,EchoParent.parentReady entry.shared cells conn (by decide)⟩
  exact ⟨up,ready,step,fork,poll,List.getElem?_eq_some_iff.mp tail |>.choose,
    by simp [available,avail,Full.empty]⟩

end Makoto.S1.HostLive.StaticFlow.Worker.Joint.Single
