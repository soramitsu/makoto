import HistorySequences

/-!
Order and ownership of boxed undo nodes. A token identifies the lifetime
of a granted box, even if its address is later reused. Byte buffers are
modeled by their contents. Pointer allocation and freeing in generated C
are checked separately for the observed traces.
-/
namespace NativeProof.HistoryOwnership
open GetAllocation HistoryTable HistoryRun HistorySequences

def paid (p : Cost) (f : Nat) : Bool :=
  p.ok && !decide (0 < f ∧ f ≤ p.calls.length)

private theorem charge_end (a b : Cost) (done : (charge a b).ok = true) :
    b.ok = true ∧ (charge a b).calls = a.calls ++ b.calls := by
  cases h : a.ok <;> simp [charge, h] at done ⊢
  exact done

-- The last request in every completed write preparation is the history box.
theorem box_last (k : Bytes) (data old : Option Bytes) (f : Nat)
    (done : paid (fees false k data old) f = true) :
    (fees false k data old).calls.getLast? = some 72 ∧
      (f = 0 ∨ (fees false k data old).calls.length < f) := by
  obtain ⟨ok, range⟩ := Bool.and_eq_true _ _ |>.mp done
  constructor
  · simp only [fees, Bool.false_eq_true, ↓reduceIte] at ok ⊢
    obtain ⟨ok, a⟩ := charge_end _ _ ok
    obtain ⟨ok, b⟩ := charge_end _ _ ok
    obtain ⟨ok, c⟩ := charge_end _ _ ok
    obtain ⟨_, d⟩ := charge_end _ _ ok
    rw [a, b, c, d]
    simp
  · simp only [Bool.not_eq_true', decide_eq_false_iff_not] at range
    omega

inductive Event where
  | stay
  | discard
  | link (node : Node)
  | pop
  deriving DecidableEq

def event (s : State) (cmd : Command) (f : Nat) (reply : Reply) : Event :=
  match cmd with
  | .edit k v =>
    let old := contents s.table k
    if depth s.stack ≥ 2 ^ 64 then .stay
    else if paid (fees false k v old) f then
      if reply = .error then .discard else .link ⟨k, old, depth s.stack⟩
    else .stay
  | .undo => if reply = .yes then .pop else .stay

inductive Change : Stack → Event → Stack → Prop where
  | stay (ns) : Change ns .stay ns
  | discard (ns) : Change ns .discard ns
  | link (ns n) : Change ns (.link n) (n :: ns)
  | pop (ns n) : Change (n :: ns) .pop ns

private theorem paid_or_error (t : TableState) (k : Bytes) (v : Option Bytes) (p : Cost)
    (f : Nat) (r : TableRun) (run : prepare t k v p f = some r) (unpaid : paid p f = false) :
    r.reply = .error () := by
  unfold prepare at run
  split at run
  · cases Option.some.inj run; rfl
  next skipped =>
    have no : p.ok = false := by simpa [paid, skipped] using unpaid
    simp [no] at run
    subst r; rfl

private theorem editing (s : State) (k : Bytes) (v saved : Option Bytes) (f : Nat)
    (room : depth s.stack < 2 ^ 64) (copy : v.isSome = true → saved = contents s.table k)
    (r : TableRun) (run : prepare s.table k v (fees false k v saved) f = some r)
    (outcome : Outcome s.table k v r) :
    let x := finishEdit s k v saved r
    Change s.stack (event s (.edit k v) f x.reply) x.state.stack := by
  have same : fees false k v saved = fees false k v (contents s.table k) := by
    cases v with
    | none => rfl
    | some _ => rw [copy rfl]
  let p := fees false k v (contents s.table k)
  rw [same] at run
  have denied := paid_or_error _ _ _ p _ _ run
  cases r with
  | mk t result calls =>
    cases result with
    | error _ =>
      cases status : paid p f <;> simp only [finishEdit, event, Nat.not_le.mpr room, ↓reduceIte,
        show fees false k v (contents s.table k) = p from rfl, status, Bool.false_eq_true] <;> constructor
    | ok old =>
      obtain ⟨_, oldEq, _⟩ := outcome
      have granted : paid p f = true := by
        cases h : paid p f with
        | false => cases denied h
        | true => rfl
      have prev : (if v.isSome then saved else old) = contents s.table k := by
        split
        · exact copy (by assumption)
        · exact oldEq
      have success : response v old ≠ .error := by cases v <;> cases old <;> simp [response]
      change paid (fees false k v (contents s.table k)) f = true at granted
      simp only [finishEdit, event, Nat.not_le.mpr room, ↓reduceIte, prev, granted, success]
      exact .link _ _

theorem transfer (s : State) (cmd : Command) (f : Nat) (r : Result) (good : Good s)
    (allowedCmd : allowed cmd) (run : execute s f cmd = some r) :
    Change s.stack (event s cmd f r.reply) r.state.stack := by
  cases cmd with
  | edit k v =>
    by_cases full : depth s.stack ≥ 2 ^ 64
    · simp [execute, full] at run
      subst r
      simp [event, full]
      exact .stay _
    let saved := if v.isSome then contents s.table k else none
    obtain ⟨out, took, ok⟩ := prepare_sound s.table k v (fees false k v saved) f good.1 allowedCmd
    have read := TableUpdates.read_view _ k good.1.placed (searchable good.1 allowedCmd)
    have eq : finishEdit s k v saved out = r := by
      cases v <;> simp [saved, contents] at took ⊢ <;> simpa [execute, full, read, took] using run
    rw [← eq]
    exact editing _ _ _ _ _ (Nat.lt_of_not_ge full) (fun h => if_pos h) _ took ok
  | undo =>
    obtain ⟨t, stack⟩ := s
    cases stack with
    | nil =>
      simp [execute] at run
      subst r
      exact .stay _
    | cons head tail =>
      obtain ⟨out, took, _⟩ := prepare_sound t head.key head.previous
        (fees true head.key head.previous none) f good.1 good.2.1
      simp [execute, took] at run
      subst r
      cases out with
      | mk next result calls => cases result <;> simp [finishUndo, event] <;> constructor

structure Ledger where
  issued : Nat
  live : List (Nat × Node)
  released : List Nat

def zero : Ledger := ⟨0, [], []⟩

def numbers : Nat → List Nat
  | 0 => []
  | n + 1 => (n + 1) :: numbers n

def ids (l : Ledger) := l.live.map Prod.fst

structure Balanced (l : Ledger) (ns : Stack) : Prop where
  nodes : l.live.map Prod.snd = ns
  accounted : List.Perm (ids l ++ l.released) (numbers l.issued)

theorem initial_balance : Balanced zero [] := ⟨rfl, List.Perm.refl _⟩

theorem unique (l : Ledger) (ns : Stack) (ok : Balanced l ns) :
    (ids l ++ l.released).Nodup := by
  have bound : ∀ n, ∀ i ∈ numbers n, i ≤ n := by
    intro n
    induction n with
    | zero => simp [numbers]
    | succ n ih => simp [numbers]; exact fun i h => Nat.le_succ_of_le (ih _ h)
  have distinct : ∀ n, (numbers n).Nodup := by
    intro n
    induction n with
    | zero => simp [numbers]
    | succ n ih =>
      rw [numbers, List.nodup_cons]
      exact ⟨fun h => Nat.not_succ_le_self n (bound _ _ h), ih⟩
  exact ok.accounted.symm.nodup (distinct _)

def advance (l : Ledger) : Event → Ledger
  | .stay => l
  | .discard => ⟨l.issued + 1, l.live, (l.issued + 1) :: l.released⟩
  | .link n => ⟨l.issued + 1, (l.issued + 1, n) :: l.live, l.released⟩
  | .pop =>
    match l.live with
    | [] => l
    | (i, _) :: rest => ⟨l.issued, rest, i :: l.released⟩

theorem balance (l : Ledger) (before after : Stack) (ev : Event)
    (old : Balanced l before) (step : Change before ev after) : Balanced (advance l ev) after := by
  cases step with
  | stay => exact old
  | discard =>
    exact ⟨old.nodes, List.perm_middle.trans (List.Perm.cons _ old.accounted)⟩
  | link =>
    exact ⟨by simp [advance, old.nodes], List.Perm.cons _ old.accounted⟩
  | pop ns n =>
    obtain ⟨count, live, released⟩ := l
    obtain ⟨same, all⟩ := old
    cases live with
    | nil => contradiction
    | cons first rest =>
      simp only [List.map_cons, List.cons.injEq] at same
      exact ⟨same.2, List.perm_middle.trans all⟩

theorem identity_on_error (s : State) (cmd : Command) (f : Nat) (l : Ledger) :
    (advance l (event s cmd f .error)).live = l.live := by
  cases cmd with
  | undo => rfl
  | edit k v =>
    simp only [event, ↓reduceIte]
    split
    · rfl
    · split <;> rfl

-- A transition which discards a newly allocated box or links it to the
-- stack can only occur after the request for that box was granted.
theorem granted_box (s : State) (k : Bytes) (v : Option Bytes) (f : Nat) (r : Reply)
    (fresh : event s (.edit k v) f r ≠ .stay) :
    let bill := fees false k v (contents s.table k)
    bill.calls.getLast? = some 72 ∧ (f = 0 ∨ bill.calls.length < f) := by
  apply box_last
  cases h : paid (fees false k v (contents s.table k)) f with
  | true => rfl
  | false => exact False.elim (fresh (by simp [event, h]))

def track (s : State) (l : Ledger) : Attempts → Option (State × Ledger)
  | [] => some (s, l)
  | (cmd, f) :: xs => do
    let r ← execute s f cmd
    track r.state (advance l (event s cmd f r.reply)) xs

theorem tracked (xs : Attempts) (s : State) (l : Ledger)
    (good : Good s) (keys : legal xs) (owned : Balanced l s.stack) :
    ∃ last rs ledger, run s xs = some (last, rs) ∧ track s l xs = some (last, ledger) ∧
      Balanced ledger last.stack ∧ (ids ledger ++ ledger.released).Nodup := by
  induction xs generalizing s l with
  | nil => exact ⟨s, [], l, rfl, rfl, owned, unique _ _ owned⟩
  | cons item rest ih =>
    obtain ⟨cmd, f⟩ := item
    have input : allowed cmd := keys _ (List.mem_cons_self ..)
    obtain ⟨r, took, correct⟩ := execute_correct s cmd f good input
    have next := balance _ _ _ _ owned (transfer _ _ _ _ good input took)
    obtain ⟨last, rs, ledger, ran, log, ok, noDup⟩ :=
      ih _ _ correct.1 (fun x hx => keys x (List.mem_cons_of_mem _ hx)) next
    exact ⟨last, r.reply :: rs, ledger, by simp [run, took, ran], by simp [track, took, log], ok, noDup⟩

theorem drained (l : Ledger) (ok : Balanced l []) :
    l.live = [] ∧ List.Perm l.released (numbers l.issued) := by
  have gone : l.live = [] := by simpa using ok.nodes
  exact ⟨gone, by simpa [ids, gone] using ok.accounted⟩

run_cmd do
  checkNativeProofAxioms ``box_last
  checkNativeProofAxioms ``transfer
  checkNativeProofAxioms ``initial_balance
  checkNativeProofAxioms ``unique
  checkNativeProofAxioms ``balance
  checkNativeProofAxioms ``identity_on_error
  checkNativeProofAxioms ``granted_box
  checkNativeProofAxioms ``tracked
  checkNativeProofAxioms ``drained

end NativeProof.HistoryOwnership
