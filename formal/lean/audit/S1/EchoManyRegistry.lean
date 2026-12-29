import EchoTerminalCheck

/-! Keep the mutex, counter and table of completed workers between granted
    spawns. The parent alone is rearmed with the next accepted socket. -/
namespace Makoto.S1.HostLive.StaticFlow.Worker.Joint.Many
open Schema Raw Full Goal Capture Tasks Tasks.Rights
open Single (cells worker parent sender fuel)
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

private theorem monotone {m : Driver} {r : Joint.Pool} {out : Tasks.State Node EchoLock.V S1.Fault}
    (h : Reachable m (.running r) out) :
    ∀ t, out = .running t → r.tasks.next ≤ t.tasks.next ∧ r.cells.next ≤ t.cells.next := by
  induction h with
  | refl => rintro t eq; cases eq; exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | @step before after _ move ih =>
    cases move with
    | @schedule s i tag q z live fire =>
      have base := ih s rfl
      intro t eq
      generalize m.dispatch q = action at fire
      cases fire <;> cases eq <;>
        simp only [Tasks.Pool.resume,Tasks.Pool.replaceCell,Table.push,Table.put] <;> omega

def registry : Tasks.Spec Node EchoLock.V where
  frame t _ := t = 10
  result t v := t = 14 ∧ v = Full.unit
  cell t _ := t = 2 ∨ t = cells.counterTag

structure Ready (r : Joint.Pool) (n x y : Nat) (q : Node) : Prop where
  good : Good owns r
  valid : r.Valid registry 10
  live : r.tasks.read mainId = some (.live 10 q)
  archived : ∀ i t, i ≠ mainId → r.tasks.read i = some t → t = .done 14 Full.unit
  stats : r.cells.read cells.mutexId = some ⟨.mutex,2,tally x y⟩
  counter : r.cells.read cells.counterId = some ⟨.atomic,cells.counterTag,EchoCounter.word n⟩
  order : y ≤ x

theorem seed (fd : Int) : Ready (Single.pool fd) 0 0 0 (start cells fd 1) := by
  refine ⟨Single.good fd,⟨(Table.valid_empty _).push ⟨fun _ => rfl,rfl⟩,
    ((Table.valid_empty _).push (.inl rfl)).push (.inr rfl)⟩,rfl,?_,rfl,rfl,Nat.le_refl _⟩
  intro i t away seen
  simp [Single.pool,Table.empty,Table.push,Table.put,show i ≠ 1 from away] at seen

def detached (fd : Int) : Node := ⟨cells.parent fd 1,.parent⟩
def rearm (r : Joint.Pool) (fd : Int) := r.resume mainId 10 (start cells fd 1)

variable {p : Schema.Program} {r u : Joint.Pool} {x y n : Nat} {fd prior : Int}
  {up : Store} {d : Turn.Code} {es : List Event}

theorem Ready.rearm (h : Ready r n x y (detached prior)) (fd : Int) :
    Ready (Many.rearm r fd) n x y (start cells fd 1) := by
  refine ⟨h.good.resume h.live (fun _ perm => perm),
    ⟨h.valid.tasks.replace h.live ⟨fun _ => rfl,rfl⟩,h.valid.cells⟩,
    by simp [Many.rearm,Tasks.Pool.resume,Table.put],?_,h.stats,h.counter,h.order⟩
  intro i t away seen
  exact h.archived i t away (by simpa [Many.rearm,Tasks.Pool.resume,Table.put,away] using seen)

def rx (es : List Event) := ((es.map Event.record).flatMap Record.received).length
def tx (es : List Event) := ((es.map Event.record).flatMap Record.acknowledged).length

private theorem solvent {rs : List Record} {l : Nat} (h : Funded l rs) :
    (rs.flatMap Record.acknowledged).length ≤ l + (rs.flatMap Record.received).length := by
  induction rs generalizing l with
  | nil => simp
  | cons r rs ih =>
    obtain ⟨_,within,rest⟩ := h
    have := ih rest
    simp only [List.flatMap_cons,List.length_append]
    omega

def ctx (p : Schema.Program) (d : Turn.Code) (es : List Event) : Context :=
  ⟨p,d.stmt,cells,es,⟨26,2⟩,26,blocked⟩

def Keeps (r v : Joint.Pool) := ∀ i, i ≠ mainId → i ≠ r.tasks.next → v.tasks.read i = r.tasks.read i

theorem advance (h : Ready r n x y (start cells fd 1))
    (fork : EchoParent.Fork p cells fd 1 up) (ok : EchoDetach.check p = true)
    (order : Ordered p es) (result : Result (ctx p d es) r fd 1 x y u)
    (a : Tail) (recognized : EchoCounter.recognize (a.atomic .service) = some .service)
    (step : plus n = ((n+1 : Nat) : Int)) :
    ∃ v, Reachable (service (ctx p d es) a) (.running r) (.running v) ∧
      Ready v (n+1) (x + rx es) (y + tx es) (detached fd) ∧
      EchoDetach.run p (back cells fd 1 r.tasks.next).snapshot = some (some r.tasks.next,cells.parent fd 1) ∧
      v.tasks.read r.tasks.next = some (.done 14 Full.unit) ∧
      (∀ k ticket, Holds owns v k ticket → ticket.key ≠ .worker r.tasks.next) ∧ Keeps r v := by
  have ne : r.tasks.next ≠ mainId := by
    intro eq
    have child := result.worker
    rw [eq,result.main] at child
    cases child
  have counts := (result.cells _ cells.legal.2.2.symm).trans h.counter
  have begin := transfer (ctx := ctx p d es) a result.reached
  obtain ⟨v,moved,stable,done,increment,preserved,rest⟩ :=
    returned (ctx := ctx p d es) a recognized result.good ne result.worker counts
  have still := (preserved mainId ne.symm).trans result.main
  obtain ⟨dispatch,release,valid,unused,live,finished⟩ :=
    detach (ctx := ctx p d es) a fork ok stable still
  let dest := v.resume mainId 10 (detached fd)
  have trace : Reachable (service (ctx p d es) a) (.running r) (.running dest) := by
    have join : ∀ z, Reachable (service (ctx p d es) a) (.running u) z →
        Reachable (service (ctx p d es) a) (.running r) z := by
      intro z walk
      induction walk with
      | refl => exact begin
      | step _ next ih => exact .step ih next
    exact .step (join _ moved) release
  have kept : Keeps r dest := by
    intro i away other
    exact (show dest.tasks.read i = v.tasks.read i from by
      simp [dest,Tasks.Pool.resume,Table.put,away]).trans
        ((preserved i other).trans (result.tasks i away other))
  have workerDone : dest.tasks.read r.tasks.next = some (.done 14 Full.unit) := finished.trans done
  have archive : ∀ i t, i ≠ mainId → dest.tasks.read i = some t → t = .done 14 Full.unit := by
    intro i t away seen
    by_cases eq : i = r.tasks.next
    · subst i; exact Option.some.inj (seen.symm.trans workerDone)
    · exact h.archived i t away ((kept i away eq).symm.trans seen)
  have stats : dest.cells.read cells.mutexId = some ⟨.mutex,2,tally (x+rx es) (y+tx es)⟩ :=
    (rest _ cells.legal.2.2).trans result.stats
  have count : dest.cells.read cells.counterId =
      some ⟨.atomic,cells.counterTag,EchoCounter.word (plus n)⟩ := increment
  rw [step] at count
  have less : tx es ≤ rx es := by simpa [tx,rx] using solvent order.order.funded
  refine ⟨dest,trace,⟨valid,?_,live,archive,stats,count,Nat.add_le_add h.order less⟩,
    dispatch,workerDone,unused,kept⟩
  obtain ⟨taskMono,cellMono⟩ := monotone trace dest rfl
  have fresh : r.tasks.next < dest.tasks.next := by
    have bound : u.tasks.next ≤ dest.tasks.next :=
      (monotone (.step moved release) dest rfl).1
    rw [result.count] at bound
    exact bound
  constructor
  · refine ⟨Nat.le_trans h.valid.tasks.1 taskMono,?_⟩
    intro i t seen
    by_cases main : i = mainId
    · subst i
      have was := (h.valid.tasks.2 _ _ h.live).1
      obtain rfl := Option.some.inj (seen.symm.trans live)
      exact ⟨⟨was.1,Nat.lt_of_lt_of_le was.2 taskMono⟩,fun _ => rfl,rfl⟩
    · have e := archive i t main seen
      subst t
      refine ⟨?_,main,rfl,rfl⟩
      by_cases eq : i = r.tasks.next
      · exact eq.symm ▸ (show 1 ≤ r.tasks.next ∧ r.tasks.next < dest.tasks.next from
          ⟨h.valid.tasks.1,fresh⟩)
      · have was := (h.valid.tasks.2 _ _ ((kept i main eq).symm.trans seen)).1
        exact ⟨was.1,Nat.lt_of_lt_of_le was.2 taskMono⟩
  · refine ⟨Nat.le_trans h.valid.cells.1 cellMono,?_⟩
    intro j cell seen
    by_cases mu : j = cells.mutexId
    · subst j
      have was := (h.valid.cells.2 _ _ h.stats).1
      obtain rfl := Option.some.inj (seen.symm.trans stats)
      exact ⟨⟨was.1,Nat.lt_of_lt_of_le was.2 cellMono⟩,.inl rfl⟩
    by_cases atomic : j = cells.counterId
    · subst j
      have was := (h.valid.cells.2 _ _ h.counter).1
      obtain rfl := Option.some.inj (seen.symm.trans count)
      exact ⟨⟨was.1,Nat.lt_of_lt_of_le was.2 cellMono⟩,.inr rfl⟩
    have original : r.cells.read j = some cell :=
      ((rest _ atomic).trans (result.cells j mu)).symm.trans seen
    have was := h.valid.cells.2 j cell original
    exact ⟨⟨was.1.1,Nat.lt_of_lt_of_le was.1.2 cellMono⟩,was.2⟩

#print axioms advance
end Makoto.S1.HostLive.StaticFlow.Worker.Joint.Many
