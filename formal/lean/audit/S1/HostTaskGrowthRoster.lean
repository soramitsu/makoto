import HostTaskGrowthWhole

/-! Check the actual second offer on the selected pool. Every
    expected worker is live in the closure with its own socket
    and both registered handles. A denial leaves the fresh id empty. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Growth
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
variable {bs : List UInt8} {p : Schema.Program} {yes allow : Bool}
    {q v u w : Mutex.Start} {r t last : Mutex.Table} {i : Nat} {x : Int}

def secondStamp (yes : Bool) : Cycle.Stamp := ⟨1,if yes then 0 else 1,0⟩

def descriptor (yes : Bool) : Int := if yes then 88 else 99

def worker (t : Mutex.Table) (i : Nat) (x : Int) : Bool :=
  match t.tasks.read i with
  | some (.live 14 w) =>
    w.ctrl.live.fid == 14 && w.ctrl.ticks == 0 && w.data.host.calls.live.fid == 14 &&
    (store w).locals[0]? == some (number x .I64) &&
    match w.aux 1,w.aux 2 with
    | some (.shared (.mutex 1)),some (.shared (.atomic 2)) => true
    | _,_ => false
  | _ => false

def roster (t : Mutex.Table) (yes allow : Bool) : Bool :=
  t.tasks.next == (if allow then firstFree yes + 1 else firstFree yes) &&
    (!yes || worker t 2 77) &&
    (if allow then worker t (firstFree yes) (descriptor yes)
     else (t.tasks.read (firstFree yes)).isNone)

def Holds (t : Mutex.Table) (i : Nat) (x : Int) : Prop :=
  ∃ w, t.tasks.read i = some (.live 14 w) ∧ w.ctrl.live.fid = 14 ∧ w.ctrl.ticks = 0 ∧
    w.data.host.calls.live.fid = 14 ∧ (store w).locals[0]? = some (number x .I64) ∧
    w.aux 1 = some (.shared (.mutex 1)) ∧ w.aux 2 = some (.shared (.atomic 2))

structure Roster (t : Mutex.Table) (yes allow : Bool) : Prop where
  cursor : t.tasks.next = (if allow then firstFree yes + 1 else firstFree yes)
  older : yes = true → Holds t 2 77
  issued : allow = true → Holds t (firstFree yes) (descriptor yes)
  refused : allow = false → t.tasks.read (firstFree yes) = none

theorem holds (ok : worker t i x = true) : Holds t i x := by
  unfold worker at ok
  split at ok <;> try contradiction
  rename_i child read
  simp only [Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨slot,ticks⟩,live⟩,socket⟩,ok⟩ := ok
  split at ok <;> try contradiction
  exact ⟨child,read,slot,ticks,live,socket,by assumption,by assumption⟩

theorem rostered (ok : roster t yes allow = true) : Roster t yes allow := by
  simp only [roster,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨cursor,old⟩,new⟩ := ok
  refine ⟨cursor,?_,?_,?_⟩
  · rintro rfl; exact holds (by simpa using old)
  · rintro rfl; exact holds new
  · rintro rfl; exact Option.isNone_iff_eq_none.mp new

theorem Roster.keep (h : Roster t yes allow) (u : Mutex.Start) :
    Roster (t.resume 1 10 u) yes allow := by
  have ne : firstFree yes ≠ 1 := by cases yes <;> decide
  refine ⟨h.cursor,?_,?_,?_⟩
  · intro grant
    simpa [Holds,Tasks.Pool.resume,Tasks.Table.put] using h.older grant
  · intro grant
    simpa [Holds,Tasks.Pool.resume,Tasks.Table.put,ne] using h.issued grant
  · intro deny
    simpa [Tasks.Pool.resume,Tasks.Table.put,ne] using h.refused deny

#print axioms holds
#print axioms rostered
#print axioms Roster.keep
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Growth
