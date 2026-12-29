import HostCellDecisionPath

/-! Read the actual task identifiers on the fork and the two possible
    orders. The only worker action preceding the service is entry from
    its closure. The scheduler may instead stop by selecting the parent
    again after the reply conversion. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Decision
open Raw.Full Choices
set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 8192

/-- After the fork, every earlier selection of task 2 entered from the
    initial closure. None consumed an action at the service entry. -/
def Earlier (path : Nat → State) (ids : Nat → Nat) (child w : Start) (i : Nat) :=
  ∀ j, 7 ≤ j → j < i → ids j = 2 →
    ∃ a : Table, path j = .running a ∧ a.tasks.read 2 = some (.live 14 child) ∧
      path (j+1) = .running (a.resume 2 14 w)

variable {m : Mutex.Machine} {path : Nat → State} {ids : Nat → Nat}
    {n i : Nat} {r a : Table} {z child w : Start} {service : Service}
    {deny accept : Post.Config}

theorem Earlier.parent (h : Earlier path ids child w i) (one : ids i = 1) :
    Earlier path ids child w (i+1) := by
  intro j lo hi two
  apply h j lo _ two
  by_cases eq : j = i
  · subst j; omega
  · omega

theorem Earlier.entry (h : Earlier path ids child w i) (pool : path i = .running a)
    (live : a.tasks.read 2 = some (.live 14 child))
    (next : path (i+1) = .running (a.resume 2 14 w)) : Earlier path ids child w (i+1) := by
  intro j lo hi two
  by_cases eq : j = i
  · subst j
    exact ⟨a,pool,live,next⟩
  · exact h j lo (by omega) two

theorem visit {k : Nat} (h : Exhaustive m r z child w deny accept service)
    (run : Run m path ids n) (last : Stopped m (path n)) (le : i ≤ n)
    (pool : path i = .running a) (stage : Stage r z child w deny accept a k) :
    i < n ∧ Chosen m a (ids i) (path (i+1)) := by
  have lt := last.before le pool (Choices.progress h stage)
  exact ⟨lt,(run i lt).task pool⟩

def Boundary (m : Mutex.Machine) (path : Nat → State) (ids : Nat → Nat) (n : Nat)
    (r : Table) (z child w : Start) (deny accept : Post.Config) (service : Service) :=
  ∃ i a k, 9 ≤ i ∧ i < 11 ∧ i < n ∧ path i = .running a ∧ Stage r z child w deny accept a k ∧
    Earlier path ids child w i ∧
    ((ids i = 1 ∧ n = i+1 ∧ path n = .fault .limit ∧ Chosen m a 1 (.fault .limit)) ∨
     (ids i = 2 ∧ a.tasks.read 2 = some (.live 14 w) ∧ Tasks.Fire m a 2 14 (service w) (path (i+1))))

private theorem pause {k : Nat} (run : Run m path ids n)
    (stage : Stage r z child w deny accept a k) (pool : path i = .running a)
    (past : Earlier path ids child w i) (lo : 9 ≤ i) (hi : i < 11)
    (lt : i < n) (one : ids i = 1) (fired : Tasks.Fire m a 1 10 (.fault .limit) (path (i+1))) :
    Boundary m path ids n r z child w deny accept service := by
  have eq : path (i+1) = .fault .limit := by
    generalize path (i+1) = t at *
    cases fired; rfl
  have atEnd : Stopped m (path (i+1)) := by rw [eq]; intro _ step; cases step
  have final := run.exact lt atEnd
  have chosen := (run i lt).task pool
  rw [one,eq] at chosen
  exact ⟨i,a,k,lo,hi,lt,pool,stage,past,.inl ⟨one,final.symm,final ▸ eq,chosen⟩⟩

private theorem next {tag j : Nat} {b : Start} {t : State}
    (fired : Tasks.Fire m a j tag (.next b) t) : t = .running (a.resume j tag b) := by
  cases fired; rfl

private theorem together (h : Exhaustive m r z child w deny accept service)
    (run : Run m path ids n) (last : Stopped m (path n)) (le : 10 ≤ n)
    (pool : path 10 = .running (((resultPool r z child true).resume 1 10 (held z true accept)).resume 2 14 w))
    (past : Earlier path ids child w 10) :
    Boundary m path ids n r z child w deny accept service := by
  obtain ⟨lt,chosen⟩ := visit h run last le pool .together
  rcases (h.together.choices _ _).mp chosen with ⟨one,fire⟩|⟨two,_,eq,fire⟩
  · exact pause run .together pool past (by decide) (by decide) lt one fire
  · cases eq
    exact ⟨_,_,_,by decide,by decide,lt,pool,.together,past,.inr ⟨two,rfl,fire⟩⟩

theorem boundary (h : Exhaustive m r z child w deny accept service)
    (run : Run m path ids n) (last : Stopped m (path n)) (le : 7 ≤ n)
    (pool : path 7 = .running r) (size : r.tasks.next = 2) : Boundary m path ids n r z child w deny accept service := by
  have worker : (resultPool r z child true).tasks.read 2 = some (.live 14 child) := by
    simp [resultPool,Tasks.Rights.fork,Tasks.Table.push,Tasks.Table.put,Tasks.Pool.resume,size]
  obtain ⟨lt,chosen⟩ := visit h run last le pool .fork
  have one : ids 7 = 1 := by
    rcases (h.start.choices _ _).mp chosen with ⟨one,_⟩|⟨_,_,eq,_⟩
    · exact one
    · contradiction
  have past : Earlier path ids child w 8 :=
    Earlier.parent (i := 7) (fun _ lo hi _ => by omega) one
  have step := (run 7 lt).move
  rw [pool] at step
  rcases (forkStep h.start).mp step with denied|granted
  · obtain ⟨lt8,reply⟩ := visit h run last lt denied .refused
    rcases (h.refused.choices _ _).mp reply with ⟨parent,act⟩|⟨_,_,eq,_⟩
    · have now := next act
      obtain ⟨lt9,cut⟩ := visit h run last lt8 now .closed
      rcases (h.closed.choices _ _).mp cut with ⟨id,fire⟩|⟨_,_,eq,_⟩
      · exact pause run .closed now (past.parent parent) (by decide) (by decide) lt9 id fire
      · contradiction
    · contradiction
  · obtain ⟨lt8,reply⟩ := visit h run last lt granted .granted
    rcases (h.granted.choices _ _).mp reply with ⟨parent,act⟩|⟨_,_,eq,act⟩
    · have now := next act
      have before := past.parent parent
      obtain ⟨lt9,other⟩ := visit h run last lt8 now .parentFirst
      rcases (h.parentFirst.choices _ _).mp other with ⟨id,fire⟩|⟨_,_,eq,fire⟩
      · exact pause run .parentFirst now before (by decide) (by decide) lt9 id fire
      · cases eq
        have nextPool := next fire
        exact together h run last lt9 nextPool (before.entry now worker nextPool)
    · cases eq
      have now := next act
      have before := past.entry granted worker now
      obtain ⟨lt9,other⟩ := visit h run last lt8 now .childFirst
      rcases (h.childFirst.choices _ _).mp other with ⟨id,fire⟩|⟨id,_,eq,fire⟩
      · have nextPool := next fire
        rw [← Post.resumeCommutes] at nextPool
        exact together h run last lt9 nextPool (before.parent id)
      · cases eq
        exact ⟨9,_,_,by decide,by decide,lt9,now,.childFirst,before,.inr ⟨id,rfl,fire⟩⟩

#print axioms visit
#print axioms boundary
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Decision
