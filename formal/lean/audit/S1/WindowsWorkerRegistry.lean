import WindowsWorkerLinks

/-! Concrete list operations at the Windows task lock. The entry point
    is the root-only list. A thread becomes visible to other tasks only
    after successful creation. No failed launch can publish a result. -/
namespace Makoto.S1.Cooperative.Lifecycle.Windows.Links
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {V : Type}

def link (s : State V) (owner : Nat) : State V :=
  ⟨s.last + 1, (s.last + 1,{owner := some owner})::s.rows⟩

def rollback (s : State V) (owner : Nat) : State V :=
  let temporary := link s owner
  ⟨temporary.last,write temporary.last none temporary.rows⟩

/-- The list changes under the lock. Allocation can fail before insertion
    and a transfer changes only the ghost owner. An update acts on the
    first matching link. The model does not track blocked callers. -/
inductive Step (s : State V) : Change V → State V → Prop where
  | fail : Step s .fail s
  | rollback (owner : Nat) (room : s.last + 1 < 2^64) :
      Step s .skip (rollback s owner)
  | launch (owner : Nat) (room : s.last + 1 < 2^64) :
      Step s (.spawn owner) (link s owner)
  | update {i a e v} (worker : 1 < i) (other : a ≠ .reserve i)
      (go : step (find i s.rows) a = some (v,e)) :
      Step s (.update i a e) ⟨s.last,write i v s.rows⟩

inductive Trace : State V → List (Change V) → State V → Prop where
  | nil (s) : Trace s [] s
  | cons {s t u a xs} : Step s a t → Trace t xs u → Trace s (a::xs) u

variable {s t : State V} {owner : Nat} {xs : List (Change V)}

theorem inserted (s : State V) (i : Nat) :
    view (link s i) = (view s).push {owner := some i} := by
  simp [view,link,Tasks.Table.push,Tasks.Table.put,find]

theorem undone (s : State V) (i : Nat) : rollback s i = ⟨s.last+1,s.rows⟩ := by
  simp [rollback,link,write]

theorem commit {a : Change V} (ok : Valid s) (move : Step s a t) :
    Valid t ∧ Commit (view s) a (view t) := by
  obtain ⟨pos,bound,order⟩ := ok
  cases move with
  | fail => exact ⟨⟨pos,bound,order⟩,.fail⟩
  | rollback i room =>
    rw [undone]
    refine ⟨⟨Nat.le.step pos,room,?_⟩,.skip room⟩
    change Ordered (s.last + 1 + 1) s.rows
    generalize s.rows = rows at order ⊢
    cases rows with
    | nil => trivial
    | cons pair ys =>
      obtain ⟨j,r⟩ := pair
      exact ⟨order.1,Nat.lt_succ_of_lt order.2.1,order.2.2⟩
  | launch i room =>
    rw [inserted]
    exact ⟨⟨Nat.le.step pos,room,Nat.succ_le_succ pos,Nat.lt_succ_self _,order⟩,
      .spawn i room⟩
  | @update i a e v worker other go =>
    have hit : find i s.rows ≠ none := by intro miss; rw [miss] at go; contradiction
    rw [visible (s := s) ⟨pos,bound,order⟩ i v hit]
    exact ⟨⟨pos,bound,writeOrdered order i v⟩,.update worker other go⟩

theorem projects (ok : Valid s) (run : Trace s xs t) :
    Valid t ∧ Interleaving (view s) xs (view t) := by
  induction run with
  | nil => exact ⟨ok,.nil _⟩
  | cons move _ ih =>
    obtain ⟨mid,action⟩ := commit ok move
    obtain ⟨last,tail⟩ := ih mid
    exact ⟨last,.cons action tail⟩

theorem reachable (run : Trace start xs t) :
    Valid t ∧ find (t.last+1) t.rows = none := by
  have ok := (projects initial run).1
  exact ⟨ok,fresh ok.2.2 (Nat.le_refl _)⟩

theorem creationFailure {past : List (Change V)} (before : Trace start past s)
    (room : s.last + 1 < 2^64) (run : Trace (rollback s owner) xs t) :
    find (s.last+1) t.rows = none ∧ xs.flatMap (actions (s.last+1)) = [] := by
  obtain ⟨ok,missing⟩ := reachable before
  rw [undone] at run
  have next := commit ok (Step.rollback owner room)
  rw [undone] at next
  exact failedThread (s := view s) (projects next.1 run).2 missing

theorem reclaimed {past : List (Change V)} (before : Trace start past s)
    (room : s.last + 1 < 2^64) (run : Trace (link s owner) xs t)
    (gone : find (s.last+1) t.rows = none) :
    Settled owner (xs.flatMap (actions (s.last+1))) := by
  have launched := (commit (reachable before).1 (Step.launch owner room)).1
  have trace := (projects launched run).2
  rw [inserted] at trace
  exact removedWorker (s := view s) trace gone

/-- The failed launch takes id 3. The joiner later removes worker 2 from
    behind worker 4. Worker 4 finishes after detach and owns disposal. -/
theorem interleaved (x y : Nat) :
    Trace start [.spawn 1,.skip,.spawn 1,.update 2 (.reserve 1) .keep,
      .update 2 (.finish x) .keep,.update 2 (.collect 1) (.copy 1 x),
      .update 4 (.detach 1) .keep,.update 4 (.finish y) (.drop y)] ⟨4,[]⟩ := by
  refine .cons (.launch 1 (by decide)) ?_
  refine .cons (.rollback 1 (by decide)) ?_
  refine .cons (.launch 1 (by decide)) ?_
  refine .cons (.update (v := some {joined := some 1}) (by decide) (by intro h; cases h) rfl) ?_
  refine .cons (.update (v := some {joined := some 1,result := some x})
    (by decide) (by intro h; cases h) rfl) ?_
  refine .cons (.update (v := none) (by decide) (by intro h; cases h) rfl) ?_
  refine .cons (.update (v := some {detached := true}) (by decide) (by intro h; cases h) rfl) ?_
  exact .cons (.update (v := none) (by decide) (by intro h; cases h) rfl) (.nil _)

theorem selfJoin {i : Nat} {e : Effect V} : ¬ Step s (.update i (.reserve i) e) t := by
  intro h
  cases h with
  | update _ other _ => exact other rfl

#print axioms interleaved
#print axioms selfJoin
#print axioms inserted
#print axioms undone
#print axioms commit
#print axioms projects
#print axioms reachable
#print axioms creationFailure
#print axioms reclaimed
end Makoto.S1.Cooperative.Lifecycle.Windows.Links
