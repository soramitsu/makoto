import HostCellTurns

/-! A selection returning none may be a real terminal step. Classify
    exhaustion using the same spent predicate as the ordinary interpreter.
    At the service entry the worker continuation remains an explicit
    argument. It receives the complete live worker, not a return value. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Choices
open Schema Raw.Full HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8192

abbrev State := Tasks.State Start Raw.Full.Value Raw.Full.Fault
abbrev Service := Start → Act

def legacy (p : Schema.Program) (o : Heap.Oracle) : Mutex.Machine :=
  combined p o (rest p (locateAt p o))

/-- Keep all previously successful actions. On an unhandled dispatch
    test the actual tick limit before asking the service to continue. -/
def route (service : Service) (q : Start) : Act → Act
  | .fault .invalid =>
    if spent Raw.machine root.budget q.ctrl then .fault .limit
    else if q.ctrl.live.fid == 7 then service q else .fault .invalid
  | action => action

def machine (p : Schema.Program) (o : Heap.Oracle) (service : Service) : Mutex.Machine :=
  {dispatch := fun q => route service q ((legacy p o).dispatch q), wrap := fun _ => AtomicWords.add}

variable {p : Schema.Program} {s : Chain} {o : Heap.Oracle} {r u : Table}
  {header launch z child w q : Start} {stop final : Post.Config} {j : Post.Task}
  {service : Service}

/-- The legacy machine can allocate an atomic *cell*, but cannot operate
    on one. Its identity wrapper is therefore unused on every run. -/
theorem noAtomic {j tag : Nat} {op : Tasks.Atomic Start Raw.Full.Value} :
    (legacy p o).dispatch q ≠ .atomic j tag op := by
  have fallback : rest p (locateAt p o) q ≠ .atomic j tag op := by
    unfold rest
    split
    · split <;> simp
    split
    · split <;> simp
    split
    · split <;> simp
    unfold dispatch
    split <;> simp
  have chooseCell (kind : Tasks.Kind) : choose p q kind ≠ .atomic j tag op := by
    unfold choose
    split <;> simp
  simp only [legacy,combined]
  split
  · exact chooseCell _
  split
  · exact chooseCell _
  split
  · cases eq : counterAct p root.budget o q 3 with
    | none => exact fallback
    | some a =>
      unfold counterAct at eq
      split at eq
      · obtain ⟨_,_,_,rfl⟩ := atomicExact eq
        simp
      · obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp eq
        simp
      · contradiction
  · cases eq : Mutex.dispatch p root.budget o q with
    | none => exact fallback
    | some a =>
      unfold Mutex.dispatch at eq
      split at eq
      · cases eq; simp [issue]
      · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
          Option.some.injEq] at eq
        obtain ⟨_,_,_,_,rfl⟩ := eq
        simp

private theorem firing {i t : Nat} {act : Act}
    (actual : (legacy p o).dispatch q = act)
    (ok : Tasks.Fire (legacy p o) r i t act (.running u)) :
    Tasks.Fire (machine p o service) r i t (route service q act) (.running u) := by
  cases ok with
  | next => exact .next
  | host a => exact .host a
  | finish a => exact .finish a
  | spawnNo => exact .spawnNo
  | spawnYes => exact .spawnYes
  | join a => exact .join a
  | newCell => exact .newCell
  | intoInner a => exact .intoInner a
  | withLock a b => exact .withLock a b
  | atomic a => exact False.elim (noAtomic actual)

theorem preserve (ok : Tasks.Step (legacy p o) (.running r) (.running u)) :
    Tasks.Step (machine p o service) (.running r) (.running u) := by
  cases ok with
  | schedule live fire => exact .schedule live (firing rfl fire)

theorem prefixRun (ok : Tasks.Reachable (legacy p o) (.running r) (.running u)) :
    Tasks.Reachable (machine p o service) (.running r) (.running u) := by
  generalize eq : Tasks.State.running u = out at ok
  induction ok generalizing u with
  | refl => cases eq; exact .refl
  | step a move ih =>
    cases eq
    cases move with
    | schedule live fire => exact .step (ih rfl) (.schedule live (firing rfl fire))

private theorem noLocate (cost : q.ctrl.ticks ≠ 57) : locateAt p o q = none := by
  have no : launchCheck q = false := by simp [launchCheck,atLoop,cost]
  simp [locateAt,no,guard]

/-- At a suspended parent the previous model has no continuing selection,
    but it can fire an invalid fault. No extra step allowance is used. -/
theorem oldCut (path : Post.Path p j z.ctrl stop final) :
    (legacy p o).dispatch (Post.suspended z j stop) = .fault .invalid := by
  let t := Post.suspended z j stop
  have no : atomic p root.budget t 3 = none := by
    cases h : atomic p root.budget t 3 with
    | none => rfl
    | some act =>
      obtain ⟨_,valid,_⟩ := atomicExact h
      have early : spent Raw.machine root.budget stop = false := (stepped valid).2.2.2.1
      rw [path.spent] at early
      contradiction
  have first : t.aux 9 = none := by cases j <;> rfl
  have second : t.aux 14 = none := by cases j <;> rfl
  have third : t.aux 13 = none := by cases j <;> rfl
  have held : (t.aux 12).isSome = true := by cases j <;> rfl
  have cost : t.ctrl.ticks = 64 := path.ticks
  have notChild : workerTurn p t = none := by
    have empty : t.aux 1 = none := by cases j <;> rfl
    simp [workerTurn,empty]
  change (legacy p o).dispatch t = _
  simp [legacy,combined,first,second,third,held,counterAct,no,rest,cost,notChild,
    dispatch,noLocate (q := t) (by omega)]

theorem cutoff (path : Post.Path p j z.ctrl stop final) :
    (machine p o service).dispatch (Post.suspended z j stop) = .fault .limit := by
  rw [machine]
  have exhausted : spent Raw.machine root.budget (Post.suspended z j stop).ctrl = true :=
    path.spent
  simp only [oldCut path,route,exhausted,if_true]

/-- Exact same live task and relation. Only its terminal fault changes. -/
theorem regression {yes : Bool} (h : Scheduled p o s header launch z child)
    (ok : Post.validate p z (Post.selected yes) = some (stop,final)) :
    let t := Post.suspended z (Post.selected yes) stop
    let a := (resultPool (incoming s o launch) z child yes).resume 1 10 t
    Tasks.Reachable (legacy p o) (.running s.firstPool) (.running a) ∧
    Tasks.Step (legacy p o) (.running a) (.fault .invalid) ∧
    Tasks.Reachable (machine p o service) (.running s.firstPool) (.running a) ∧
    Tasks.Step (machine p o service) (.running a) (.fault .limit) ∧
    (Raw.step Raw.machine p root.budget
      (Post.advice (Post.selected yes) (Post.nextSite (Post.selected yes))) stop).status =
      .abort .steps := by
  intro t a
  have here : a.tasks.read 1 = some (.live 10 t) := rfl
  have reach := (Post.parentTurn h ok).1
  have path : Post.Path p (Post.selected yes) z.ctrl stop final := (Post.fromSpawn h yes ok).1.path
  refine ⟨reach,.schedule here ?_,prefixRun reach,.schedule here ?_,path.rejected⟩
  · rw [oldCut path]; exact .fault
  · rw [cutoff path]; exact .fault

variable {g : Func} {body : Goal.EchoStart.Body}

theorem oldService (h : Child.Dispatch p g body z root.budget cells 1 0 child w) :
    (legacy p o).dispatch w = .fault .invalid := by
  obtain ⟨_,_,_,_,_,_,_,worker,_⟩ := h.controls
  have cost : w.ctrl.ticks = 1 := by rw [worker]; rfl
  have name : w.ctrl.live.fid = 7 := by rw [worker]; rfl
  have miss : advance p root.budget w (.take 12 8 24 7) = none := by
    simp [advance,name,guard]
  have no : Mutex.make p root.budget w = none := by simp [Mutex.make,miss]
  simp [legacy,combined,h.held.2,Child.rights,Mutex.dispatch,no,Mutex.wrap,
    rest,cost,name,dispatch,noLocate (q := w) (by omega)]

theorem forward (h : Child.Dispatch p g body z root.budget cells 1 0 child w) :
    (machine p o service).dispatch w = service w := by
  obtain ⟨_,_,_,_,_,_,_,worker,_⟩ := h.controls
  have name : w.ctrl.live.fid = 7 := by rw [worker]; rfl
  have cost : w.ctrl.ticks = 1 := by rw [worker]; rfl
  have free : spent Raw.machine root.budget w.ctrl = false := by
    unfold spent
    split <;> simp [cost,root]
  simp [machine,oldService h,route,free,name]

#print axioms noAtomic
#print axioms preserve
#print axioms prefixRun
#print axioms regression
#print axioms forward
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Choices
