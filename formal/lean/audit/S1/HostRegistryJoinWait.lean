import CooperativeCore

/-! Waiting slots retain their suspended state. A dispatch that can block
    cannot fall through to a subsequent command in the same task. -/
namespace Makoto.S1.Cooperative.Network.Registry.JoinWait
open Schema
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 8192

variable {C V : Type} {s : Pool V} {c : Codes V}

private def Rest (xs : Queue Unit V) := ∀ t ∈ xs, Clean t.status
private def Good (s : Pool V) := Rest s.rest ∧ (s.stop = .live → Active s.current)
private def Post (s : Pool V) (sw : Bool) :=
  Rest s.rest ∧ Clean s.current ∧ (sw = false → Active s.current)

private theorem awake {m : Meta V} (h : Active m) : Clean m := by
  simp [Clean,h.1]

private theorem saved (r : Rest s.rest) (m : Meta V) (ok : Clean m) :
    Rest (save s m).rest := by
  have perm : (save s m).rest.Perm (⟨m,()⟩ :: s.rest) := List.mergeSort_perm _ _
  intro t mem
  rcases List.mem_cons.mp (perm.mem_iff.mp mem) with rfl | h
  · exact ok
  · exact r t h

private theorem edited (r : Rest s.rest) (i : Nat) (f : Meta V → Meta V)
    (ok : ∀ m, Clean m → Clean (f m)) : Rest (replace s i f).rest := by
  intro t mem
  obtain ⟨u,h,rfl⟩ := List.mem_map.mp mem
  split
  · exact ok u.status (r u h)
  · exact r u h

private theorem picked (r : Rest s.rest) : Good (schedule c s) := by
  cases clear : s.locks with
  | cons => simp [Good,schedule,clear,invalid,r]
  | nil =>
    cases found : pick s.seed s.rest with
    | none => simp [Good,schedule,clear,found,r]
    | some p =>
      have h := scheduleReady c s clear p found
      refine ⟨?_,fun _ => h.1⟩
      rw [h.2.2.2]
      exact fun t mem => r t (List.mem_filter.mp mem).1

private theorem finished (r : Rest s.rest) (a : Active s.current) (v : V) :
    Good (finish c s v) := by
  unfold finish
  split
  · simp [Good,Rest]
  apply picked
  split
  · exact edited r _ (fun m => m.woken v) (fun _ _ => trivial)
  split
  · exact r
  exact saved r _ (by simp [Clean,a.1])

private theorem joined (r : Rest s.rest) (a : Active s.current) (i : Nat) (wait : Bool) :
    Post (joinOrDetach s i wait) wait := by
  unfold joinOrDetach
  split
  · exact ⟨r,awake a,fun _ => a⟩
  split
  · exact ⟨fun t mem => r t (List.mem_filter.mp mem).1,awake a,fun _ => a⟩
  split
  · rename_i yes
    exact ⟨r,a.2,by simp [yes]⟩
  exact ⟨edited r i (fun m => {m with detached := true})
    (fun m h => by cases w : m.wait <;> simp [Clean,w] at h ⊢ <;> exact h),
    awake a,fun _ => a⟩

private theorem blocked (r : Rest s.rest) (u : Meta V × Option V) (ok : Clean u.1) :
    Post (block s u) true := by
  unfold block record
  split <;> exact ⟨r,ok,by simp⟩

variable [DecidableEq V]

private theorem synced (r : Rest s.rest) (a : Active s.current) (c : Codes V) (v : Answer V)
    (op : SyncOp) : Post (sync c s v op) (switches (.sync op)) := by
  cases op with
  | TaskJoin => exact joined r a v.arg true
  | TaskDetach => exact joined r a v.arg false
  | TaskUnpark =>
    simp only [sync]
    split
    · exact ⟨r,awake a,fun _ => a⟩
    exact ⟨edited r v.arg (unpark c) (fun m h => (changes (Change.signal m) h).1),
      awake a,fun _ => a⟩
  | TaskPark =>
    exact blocked r (park c s.now v.arg s.current)
      (changes (Change.parking _ a _ _) (awake a)).1
  | TaskCancel =>
    exact ⟨edited r v.arg (cancel c) (fun m h => (changes (Change.request m) h).1),
      awake a,fun _ => a⟩
  | TaskYield | TaskCurrent | TaskId | RuntimeWorkers | AtomicNew | MutexNew =>
    exact ⟨r,awake a,fun _ => a⟩
  | _ => simp only [sync]; split <;> exact ⟨r,awake a,fun _ => a⟩

private theorem effected (r : Rest s.rest) (a : Active s.current) (c : Codes V) (v : Answer V)
    (op : Op) : Post (effect c s v op) (switches op) := by
  cases op with
  | spawn _ =>
    simp only [effect,spawn]
    split
    · exact ⟨saved r {id := s.next} trivial,awake a,fun _ => a⟩
    exact ⟨r,awake a,fun _ => a⟩
  | sync o => exact synced r a c v o
  | sleep rel =>
    exact blocked r (sleep c s.now v.arg rel s.current)
      (changes (Change.sleeping _ a _ _ _) (awake a)).1
  | enterLock => simp only [effect]; split <;> exact ⟨r,awake a,fun _ => a⟩
  | _ => exact ⟨r,awake a,fun _ => a⟩

private theorem transitGood (r : Rest s.rest) (a : Active s.current) (c : Codes V)
    (v : Answer V) (op : Op) (status : Raw.Status) (mark : Raw.Mark)
    (plain : status = .running → switches op = false) :
    Good (transit c s v op status mark) := by
  cases status with
  | abort => exact ⟨r,by simp [transit]⟩
  | returned => exact finished r a v.value
  | running =>
    have h := effected r a c v op
    exact ⟨h.1,fun _ => h.2.2 (plain rfl)⟩
  | switched =>
    let t := match mark with
      | .wait => s
      | .ret => unlock s v.value
      | _ => effect c s v op
    have h : Post t (switches op) := by
      unfold t
      cases mark with
      | wait => exact ⟨r,awake a,fun _ => a⟩
      | ret => unfold unlock; (repeat' split) <;> exact ⟨r,awake a,fun _ => a⟩
      | _ => exact effected r a c v op
    change Good (match t.stop with
      | .live => schedule c (save t t.current)
      | _ => t)
    cases halt : t.stop
    · exact picked (saved h.1 _ h.2.1)
    all_goals exact ⟨h.1,by simp [halt]⟩

private theorem planned {p : Program} {stmt : Stmt} {a : Raw.Advice}
    (yes : switches (Network.decode p stmt) = true) (sw : a.switches = true) :
    Raw.plan p a stmt = .switch ∨ Raw.plan p a stmt = .fault .leaf := by
  cases kind : stmt.kind <;> try simp [Network.decode,kind,switches] at yes
  case Call dst target args ghosts =>
    cases target with
    | Fn i =>
      cases index : p.fns[i]? with
      | none => simp [index] at yes
      | some g =>
        cases body : g.body with
        | some => simp [index,body] at yes
        | none => cases failed : a.failed <;> simp [Raw.plan,kind,Raw.invoke,index,body,sw,failed]

omit [DecidableEq V] in
theorem running (cur : Raw.Cursor C) (p : Program) (b : Raw.Budget) (s : Pool V)
    (v : Answer V) (x : Raw.Config C)
    (step : (Raw.step cur p b (advise s v (command cur p x)) {x with ticks := s.spent}).status =
      .running) : switches (command cur p x) = false := by
  unfold command at step ⊢
  cases top : x.live.stack with
  | nil => rfl
  | cons k tail =>
    cases k with
    | loop => rfl
    | block code =>
      simp only
      cases found : cur.fetch code with
      | none => rfl
      | some pair =>
        obtain ⟨stmt,next⟩ := pair
        simp only [Option.map_some,Option.getD_some]
        cases yes : switches (Network.decode p stmt) with
        | false => rfl
        | true =>
          simp only [Raw.step,top,Raw.dispatch,found,Raw.fetch,Option.map_some,
            Option.getD_some] at step
          split at step
          · cases step
          split at step
          · cases step
          have sw : (advise s v (Network.decode p stmt)).switches = true := yes
          rcases planned yes sw with act|act <;> rw [act] at step <;> cases step

private theorem tickGood (cur : Raw.Cursor C) (p : Program) (b : Raw.Budget) (c : Codes V)
    (x : System C V) (v : Answer V) (h : Good x.pool) : Good (tick cur p b c x v).pool := by
  unfold tick
  split
  · rename_i live
    split
    · exact ⟨h.1,by simp [invalid]⟩
    · simp only [commit]
      apply transitGood
      · exact h.1
      · exact h.2 live
      · apply running
  · exact h

private theorem runGood (cur : Raw.Cursor C) (p : Program) (b : Raw.Budget) (c : Codes V)
    (x : System C V) (xs : List (Answer V)) (h : Good x.pool) :
    Good (run cur p b c x xs).pool := by
  induction xs generalizing x with
  | nil => exact h
  | cons v _ ih => exact ih _ (tickGood cur p b c x v h)

theorem clean (cur : Raw.Cursor C) (p : Program) (b : Raw.Budget) (c : Codes V)
    (fid : Nat) (seed : Seed) (xs : List (Answer V)) :
    let s := (run cur p b c (initial cur p fid seed) xs).pool
    (∀ t ∈ s.rest, Clean t.status) ∧ (s.stop = .live → Active s.current) :=
  runGood cur p b c _ xs ⟨by simp [initial,Rest],fun _ => ⟨rfl,rfl,rfl⟩⟩

#print axioms running
#print axioms clean
end Makoto.S1.Cooperative.Network.Registry.JoinWait
