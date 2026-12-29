import HostCellChoicesBound

/-! Prove that no scheduler choice can leave the checked setup path.
    The main task is the sole live entry until the spawn instruction.
    Allocation replies come from the supplied oracle, independently
    of scheduler decisions. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Choices
open Schema Raw.Full HostReserve.VC.Package.Echo.Parent
set_option autoImplicit false
set_option maxHeartbeats 4900000
set_option maxRecDepth 8192

def Unique (m : Mutex.Machine) (r : Table) (out : State) :=
  ∀ u, Tasks.Step m (.running r) u ↔ u = out

inductive Forced (m : Mutex.Machine) (r : Table) : Nat → State → Prop where
  | start : Forced m r 0 (.running r)
  | step {n a t} : Forced m r n (.running a) → Unique m a t → Forced m r (n+1) t

variable {m : Mutex.Machine} {r a : Table} {v : Raw.Full.Value}
    {t : State} {n : Nat} {q u : Start}

theorem Forced.reached (h : Forced m r n t) : Tasks.Reachable m (.running r) t := by
  induction h with
  | start => exact .refl
  | step _ next ih => exact .step ih ((next _).mpr rfl)

theorem Forced.agrees (h : Forced m r n t) (path : Nat → State)
    (start : path 0 = .running r) (move : ∀ i, i < n → Tasks.Step m (path i) (path (i+1))) :
    path n = t := by
  induction h with
  | start => exact start
  | @step n a t _ next ih =>
    have done := ih (fun i size => move i (by omega))
    have last := move n (by omega)
    rw [done] at last
    exact (next _).mp last

private theorem Solo.allocate (h : Solo r q) {c : Tasks.Cell Raw.Full.Value} {k : Nat → Start}
    (act : m.dispatch q = .newCell c k) :
    Unique m r (.running {r.resume 1 10 (k r.cells.next) with cells := r.cells.push c}) := by
  intro u
  rw [(h.row act).step]
  constructor
  · rintro (run|⟨_,eq,_⟩)
    · cases run; rfl
    · contradiction
  · rintro rfl; exact .inl .newCell

private theorem Solo.go (h : Solo r q) (act : m.dispatch q = .next u) :
    Unique m r (.running (r.resume 1 10 u)) := fun _ => onlyStep (h.row act)

private theorem Solo.returns (h : Solo r q) (act : m.dispatch q = .ret v) :
    Unique m r (.exit v) := by
  intro u
  rw [(h.row act).step]
  constructor
  · rintro (run|⟨_,eq,_⟩)
    · cases run with
      | exit => rfl
      | finish ne => exact False.elim (ne rfl)
    · contradiction
  · rintro rfl; exact .inl (.exit rfl)

variable {p : Schema.Program} {s : Chain} {o : Heap.Oracle} {service : Service}

theorem initialOnly : Solo s.firstPool s.first.before := by
  refine ⟨rfl,fun i ne => ?_⟩
  simp [Chain.firstPool,initial,Tasks.Table.push,Tasks.Table.empty,Tasks.Table.put,ne]

theorem mutexForced (h : Ready p s) :
    Forced (machine p o service) s.firstPool 2 (.running (s.first.pool o)) ∧
    Solo (s.first.pool o) (s.first.sent o) := by
  have clear (i : Nat) : s.first.before.aux i = none := by
    obtain ⟨_,_,_,_,_,_,all⟩ := (actual h.first.read).state
    rw [(all grant).blank]
  have alloc : (legacy p o).dispatch s.first.before = issue s.first.change := by
    simp [legacy,combined,clear,Mutex.dispatch,h.first.first]
  have pub : (legacy p o).dispatch (created s.first.change 1) = .next (s.first.sent o) := by
    have act := (Mutex.next (j := 1) h.first.first (by decide) h.first.second h.first.vacant o).2
    have empty (i : Nat) (ne : i ≠ 8) : (created s.first.change 1).aux i = none := by
      have blank : s.first.change.after.aux i = none := by
        rw [(made h.first.first).frame]; exact clear i
      simp [created,setSlot,ne,blank]
    simp only [legacy,combined,empty 14 (by decide),empty 9 (by decide),empty 12 (by decide),
      Option.isSome_none,Bool.false_eq_true,ite_false,act]
    rfl
  have one : (machine p o service).dispatch s.first.before = issue s.first.change := by
    simp [machine,alloc,issue,route]
  have two : (machine p o service).dispatch (created s.first.change 1) = .next (s.first.sent o) := by
    simp [machine,pub,route]
  have live : Solo (fresh s.firstPool s.first.change) (created s.first.change 1) :=
    initialOnly.resume _
  exact ⟨.step (.step .start (initialOnly.allocate one)) (live.go two),live.resume _⟩

theorem counterForced (h : Ready p s) (pass : o 0 = true) :
    Forced (machine p o service) s.firstPool 5 (.running (s.post o)) ∧
    Solo (s.post o) (s.sent o) := by
  obtain ⟨prefixRunProof,live⟩ := mutexForced (service := service) (o := o) h
  have chooseFirst : (legacy p o).dispatch (s.first.sent o) = .next (s.mid o) := by
    unfold legacy
    rw [(h.beforeChoice o _).2,choose,(h.mutex pass).1]
  have useFirst : (machine p o service).dispatch (s.first.sent o) = .next (s.mid o) := by
    simp [machine,chooseFirst,route]
  have resumed : Solo (s.resumed o) (s.mid o) := live.resume _
  have free : (s.mid o).aux 14 = none := by
    have clear : s.first.before.aux 14 = none := by
      obtain ⟨_,_,_,_,_,_,all⟩ := (actual h.first.read).state
      rw [(all grant).blank]
    change (s.first.sent o).aux 14 = none
    have blank : s.first.change.after.aux 14 = none := by
      rw [(made h.first.first).frame]; exact clear
    simp [Ticket.sent,output,published,created,setSlot,blank]
  have ready : (s.mid o).aux 9 = none := rfl
  have kept : ((s.mid o).aux 12).isSome = true := rfl
  obtain ⟨a,_,b⟩ := counterActions (h.counter o) (by decide : 0 < 2) o 3
  have one : (machine p o service).dispatch (s.mid o) =
      .newCell ⟨.atomic,3,EchoCounter.word 0⟩ (register (s.mid o) s.ctrl) := by
    simp [machine,legacy,combined,free,ready,kept,a,route]
  let q := register (s.mid o) s.ctrl 2
  have two : (machine p o service).dispatch q = .next (s.sent o) := by
    have x : q.aux 14 = none := free
    have y : q.aux 9 = none := ready
    have z : (q.aux 12).isSome = true := rfl
    dsimp only [q] at x y z
    simp [q,machine,legacy,combined,x,y,z,b,route,Chain.sent]
  have between : Solo (CellStep.created (s.resumed o) 1 10 (s.mid o) s.ctrl 3) q := resumed.resume _
  exact ⟨.step (.step (.step prefixRunProof (live.go useFirst)) (resumed.allocate one)) (between.go two),
    between.resume _⟩

theorem deniedSetup (h : Ready p s) (no : (o 0 && o 1) = false) :
    Forced (machine p o service) s.firstPool (if o 0 then 6 else 3) (.exit (number 2 .U8)) := by
  cases pass : o 0 with
  | false =>
    obtain ⟨prefixRunProof,live⟩ := mutexForced (service := service) (o := o) h
    have ret : (legacy p o).dispatch (s.first.sent o) = .ret (number 2 .U8) := by
      unfold legacy
      rw [(h.beforeChoice o _).2,choose,(h.early pass).1]
    exact .step prefixRunProof (live.returns (by simp [machine,ret,route]))
  | true =>
    simp only [pass,Bool.true_and] at no
    obtain ⟨prefixRunProof,live⟩ := counterForced (service := service) h pass
    have ret : (legacy p o).dispatch (s.sent o) = .ret (number 2 .U8) := by
      unfold legacy
      rw [(h.afterChoice pass _).2,choose,(h.fail pass no).1]
    exact .step prefixRunProof (live.returns (by simp [machine,ret,route]))

theorem grantedSetup (h : Ready p s) (one : o 0 = true) (two : o 1 = true) :
    Forced (machine p o service) s.firstPool 6 (.running (s.finished o)) ∧
    Solo (s.finished o) (s.success o) := by
  obtain ⟨prefixRunProof,live⟩ := counterForced (service := service) h one
  have take : (legacy p o).dispatch (s.sent o) = .next (s.success o) := by
    unfold legacy
    rw [(h.afterChoice one _).2,choose,(h.finish one two).1]
  exact ⟨.step prefixRunProof (live.go (by simp [machine,take,route])),live.resume _⟩

#print axioms Forced.agrees
#print axioms mutexForced
#print axioms counterForced
#print axioms deniedSetup
#print axioms grantedSetup
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Choices
