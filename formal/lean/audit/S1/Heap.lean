import Std

/-! The value semantics of the non-environment HeapOp family (Core §6.4).
    Inputs have already been evaluated. In an instantiation with refinements,
    α is the subtype of admissible elements. The caller must have checked
    ownership, the Copy bound on extension and the layout used for reserve.
    The rules-2 interface forgets the growth policy and the oracle cursor. -/

namespace Makoto.S1.Heap

abbrev Oracle := Nat → Bool

structure Vec (α : Type) where
  elems : List α
  cap : Nat

variable {α : Type}

def usizeMax : Nat := 2 ^ 64 - 1

def Vec.Wf (v : Vec α) : Prop := v.elems.length ≤ v.cap ∧ v.cap ≤ usizeMax

-- A stride of zero represents an unavailable layout. Natural division
-- gives a limit of zero in this case, as in the interpreter.
def limit (stride : Nat) : Nat := 2 ^ 62 / stride

inductive Call (α : Type) where
  | vecNew
  | vecTryReserve (v : Vec α) (n stride : Nat)
  | vecPush (v : Vec α) (x : α)
  | vecPop (v : Vec α)
  | vecInsert (v : Vec α) (i : Nat) (x : α)
  | vecRemove (v : Vec α) (i : Nat)
  | vecSwapRemove (v : Vec α) (i : Nat)
  | vecTruncate (v : Vec α) (n : Nat)
  | vecExtendFromSlice (v : Vec α) (xs : List α)
  | vecReverse (xs : List α)
  | vecCapacity (v : Vec α)
  | sliceSwap (xs : List α) (i j : Nat)
  | boxTryNew (x : α)
  | sharedTryNew (x : α)
  | sharedClone (x : α)
  | memReplace (old x : α)
  | memSwap (x y : α)

-- The result constructor fixes the number and type of mutable outputs.
-- Box and Shared both have their payload as their specification value.
inductive Reply (α : Type) where
  | fresh (v : Vec α)
  | reserved (ok : Bool) (v : Vec α)
  | changed (v : Vec α)
  | popped (x : Option α) (v : Vec α)
  | removed (x : α) (v : Vec α)
  | slice (xs : List α)
  | capacity (n : Nat)
  | allocated (x : Option α)
  | cloned (x : α)
  | replaced (result x : α)
  | swapped (x y : α)

-- The ordinal counts actual allocation attempts across calls. A size
-- refusal or a reservation served out of spare space consumes no input.
def draws : Call α → Nat
  | .vecTryReserve v n stride =>
    if v.cap < v.elems.length + n ∧ v.elems.length + n ≤ limit stride then 1 else 0
  | .boxTryNew _ | .sharedTryNew _ => 1
  | _ => 0

private def reserve (oracle : Oracle) (k : Nat) (v : Vec α) (n stride : Nat) :
    Reply α × Nat :=
  let want := v.elems.length + n
  let maxCap := limit stride
  if want ≤ v.cap then (.reserved true v, k)
  else if want ≤ maxCap then
    if oracle k then
      let cap := if v.cap ≤ maxCap / 2 ∧ v.cap * 2 > want then v.cap * 2 else want
      (.reserved true { v with cap }, k + 1)
    else (.reserved false v, k + 1)
  else (.reserved false v, k)

/-- A failed precondition returns no transition. An allocation refusal
    returns a normal reply, even if the requested length exceeds usize. -/
def run (oracle : Oracle) (next : Nat) : Call α → Option (Reply α × Nat)
  | .vecNew => some (.fresh ⟨[], 0⟩, next)
  | .vecTryReserve v n stride => some (reserve oracle next v n stride)
  | .vecPush v x =>
    if v.elems.length < v.cap then some (.changed ⟨v.elems ++ [x], v.cap⟩, next) else none
  | .vecPop v => some (.popped v.elems.getLast? ⟨v.elems.dropLast, v.cap⟩, next)
  | .vecInsert v i x =>
    if i ≤ v.elems.length ∧ v.elems.length < v.cap then
      some (.changed ⟨v.elems.take i ++ x :: v.elems.drop i, v.cap⟩, next)
    else none
  | .vecRemove v i =>
    if h : i < v.elems.length then
      some (.removed v.elems[i] ⟨v.elems.eraseIdx i, v.cap⟩, next)
    else none
  | .vecSwapRemove v i =>
    if h : i < v.elems.length then
      let last := v.elems[v.elems.length - 1]'(by omega)
      some (.removed v.elems[i] ⟨v.elems.dropLast.set i last, v.cap⟩, next)
    else none
  | .vecTruncate v n => some (.changed ⟨v.elems.take n, v.cap⟩, next)
  | .vecExtendFromSlice v xs =>
    if v.elems.length + xs.length ≤ v.cap then
      some (.changed ⟨v.elems ++ xs, v.cap⟩, next)
    else none
  | .vecReverse xs => some (.slice xs.reverse, next)
  | .vecCapacity v => some (.capacity v.cap, next)
  | .sliceSwap xs i j =>
    if hi : i < xs.length then
      if hj : j < xs.length then some (.slice ((xs.set i xs[j]).set j xs[i]), next)
      else none
    else none
  | .boxTryNew x | .sharedTryNew x =>
    some (.allocated (if oracle next then some x else none), next + 1)
  | .sharedClone x => some (.cloned x, next)
  | .memReplace old x => some (.replaced old x, next)
  | .memSwap x y => some (.swapped y x, next)

-- The eleven contracts from std/intrinsics.spec.mkt. The other operations
-- have value semantics but a rules-2 proof must still reject them (U0007).
def declared : Call α → Bool
  | .vecNew | .vecTryReserve .. | .vecPush .. | .vecExtendFromSlice ..
  | .vecRemove .. | .memReplace .. | .vecCapacity .. | .sliceSwap ..
  | .boxTryNew _ | .sharedTryNew _ | .sharedClone _ => true
  | .vecPop _ | .vecInsert .. | .vecSwapRemove .. | .vecTruncate ..
  | .vecReverse _ | .memSwap .. => false

def Pre : Call α → Prop
  | .vecNew | .boxTryNew _ | .sharedTryNew _ | .sharedClone _
  | .memReplace .. | .memSwap .. => True
  | .vecTryReserve v n _ | .vecTruncate v n => v.Wf ∧ n ≤ usizeMax
  | .vecPush v _ => v.Wf ∧ v.elems.length < v.cap
  | .vecPop v | .vecCapacity v => v.Wf
  | .vecInsert v i _ => v.Wf ∧ i ≤ v.elems.length ∧ v.elems.length < v.cap
  | .vecRemove v i | .vecSwapRemove v i => v.Wf ∧ i < v.elems.length
  | .vecExtendFromSlice v xs => v.Wf ∧ v.elems.length + xs.length ≤ v.cap
  | .vecReverse xs => xs.length ≤ usizeMax
  | .sliceSwap xs i j => xs.length ≤ usizeMax ∧ i < xs.length ∧ j < xs.length

def Reply.Wf : Reply α → Prop
  | .fresh v | .reserved _ v | .changed v | .popped _ v | .removed _ v => v.Wf
  | .slice xs => xs.length ≤ usizeMax
  | .capacity n => n ≤ usizeMax
  | .allocated _ | .cloned _ | .replaced .. | .swapped .. => True

def Post (op : Call α) (r : Reply α) : Prop :=
  r.Wf ∧ match op with
  | .vecNew => r = .fresh ⟨[], 0⟩
  | .vecTryReserve v n _ => ∃ ok w, r = .reserved ok w ∧ w.elems = v.elems ∧
      (ok = true → v.elems.length + n ≤ w.cap) ∧ (ok = false → w.cap = v.cap)
  | .vecPush v x => r = .changed ⟨v.elems ++ [x], v.cap⟩
  | .vecPop v => r = .popped v.elems[v.elems.length - 1]?
      ⟨v.elems.take (v.elems.length - 1), v.cap⟩
  | .vecInsert v i x => r = .changed ⟨v.elems.take i ++ x :: v.elems.drop i, v.cap⟩
  | .vecRemove v i => ∃ x, v.elems[i]? = some x ∧
      r = .removed x ⟨v.elems.take i ++ v.elems.drop (i + 1), v.cap⟩
  | .vecSwapRemove v i => ∃ x y, v.elems[i]? = some x ∧ v.elems.getLast? = some y ∧
      r = .removed x ⟨v.elems.dropLast.set i y, v.cap⟩
  | .vecTruncate v n => r = .changed ⟨v.elems.take (min n v.elems.length), v.cap⟩
  | .vecExtendFromSlice v xs => r = .changed ⟨v.elems ++ xs, v.cap⟩
  | .vecReverse xs => r = .slice xs.reverse
  | .vecCapacity v => r = .capacity v.cap
  | .sliceSwap xs i j => ∃ x y, xs[i]? = some x ∧ xs[j]? = some y ∧
      r = .slice ((xs.set i y).set j x) ∧ ((xs.set i y).set j x).length = xs.length
  | .boxTryNew x | .sharedTryNew x => ∃ o, r = .allocated o ∧ ∀ y, o = some y → y = x
  | .sharedClone x => r = .cloned x
  | .memReplace old x => r = .replaced old x
  | .memSwap x y => r = .swapped y x

def wp (op : Call α) (Q : Reply α → Prop) := Pre op ∧ ∀ r, Post op r → Q r

def rules2Wp (op : Call α) (Q : Reply α → Prop) := declared op = true ∧ wp op Q

private theorem reserve_spec {v : Vec α} (wf : v.Wf) (n stride : Nat) (o : Oracle) (k : Nat) :
    Post (.vecTryReserve v n stride) (reserve o k v n stride).1 ∧
    (reserve o k v n stride).2 = k + draws (.vecTryReserve v n stride) := by
  have bound : limit stride ≤ usizeMax :=
    Nat.le_trans (Nat.div_le_self _ _) (by decide)
  unfold Vec.Wf at wf
  by_cases room : v.elems.length + n ≤ v.cap
  · simp [reserve, room, draws, Nat.not_lt_of_ge room, Post, Reply.Wf, Vec.Wf, wf]
  by_cases fits : v.elems.length + n ≤ limit stride
  · have lt : v.cap < v.elems.length + n := Nat.lt_of_not_ge room
    cases ans : o k
    · simp [reserve, room, fits, ans, draws, lt, Post, Reply.Wf, Vec.Wf, wf]
    by_cases grow : v.cap ≤ limit stride / 2 ∧ v.cap * 2 > v.elems.length + n
    · simp [reserve, room, fits, ans, grow, draws, lt, Post, Reply.Wf, Vec.Wf]
      omega
    · simp [reserve, room, fits, ans, grow, draws, lt, Post, Reply.Wf, Vec.Wf]
      omega
  · simp [reserve, room, fits, draws, Post, Reply.Wf, Vec.Wf, wf]

theorem run_spec {op : Call α} (h : Pre op) (oracle : Oracle) (next : Nat) :
    ∃ r n, run oracle next op = some (r, n) ∧ Post op r ∧ n = next + draws op := by
  cases op with
  | vecTryReserve v n stride =>
    exact ⟨_, _, rfl, reserve_spec h.1 n stride oracle next⟩
  | vecPush v x =>
    rw [run, if_pos h.2]
    exact ⟨_, _, rfl, ⟨⟨by simpa using h.2, h.1.2⟩, rfl⟩, rfl⟩
  | vecInsert v i x =>
    rw [run, if_pos h.2]
    refine ⟨_, _, rfl, ⟨⟨?_, h.1.2⟩, rfl⟩, rfl⟩
    simp
    have := h.2
    omega
  | vecRemove v i =>
    rw [run, dif_pos h.2]
    refine ⟨_, _, rfl, ⟨⟨?_, h.1.2⟩, _, List.getElem?_eq_getElem h.2, ?_⟩, rfl⟩
    · simp [List.length_eraseIdx_of_lt h.2]
      have := h.1.1
      omega
    · rw [List.eraseIdx_eq_take_drop_succ]
  | vecSwapRemove v i =>
    rw [run, dif_pos h.2]
    have last : v.elems.length - 1 < v.elems.length := by have := h.2; omega
    refine ⟨_, _, rfl, ⟨⟨?_, h.1.2⟩, _, _, List.getElem?_eq_getElem h.2,
        List.getLast?_eq_getElem?.trans (List.getElem?_eq_getElem last), rfl⟩, rfl⟩
    simp
    have := h.1.1
    omega
  | vecExtendFromSlice v xs =>
    rw [run, if_pos h.2]
    exact ⟨_, _, rfl, ⟨⟨by simpa using h.2, h.1.2⟩, rfl⟩, rfl⟩
  | sliceSwap xs i j =>
    rw [run, dif_pos h.2.1, dif_pos h.2.2]
    exact ⟨_, _, rfl, ⟨by simpa [Reply.Wf] using h.1, _, _, List.getElem?_eq_getElem h.2.1,
        List.getElem?_eq_getElem h.2.2, rfl, by simp⟩, rfl⟩
  | vecPop v =>
    refine ⟨_, _, rfl, ⟨⟨?_, h.2⟩, ?_⟩, rfl⟩
    · simp
      have := h.1
      omega
    · rw [List.getLast?_eq_getElem?, List.dropLast_eq_take]
  | vecTruncate v n =>
    refine ⟨_, _, rfl, ⟨⟨?_, h.1.2⟩, ?_⟩, rfl⟩
    · simp
      have := h.1.1
      omega
    · by_cases le : n ≤ v.elems.length
      · simp [Nat.min_eq_left le]
      · simp [Nat.min_eq_right (Nat.le_of_not_ge le), List.take_of_length_le (Nat.le_of_not_ge le)]
  | vecReverse xs => exact ⟨_, _, rfl, ⟨by simpa [Reply.Wf] using h, rfl⟩, rfl⟩
  | vecCapacity v => exact ⟨_, _, rfl, ⟨h.2, rfl⟩, rfl⟩
  | boxTryNew x | sharedTryNew x =>
    refine ⟨_, _, rfl, ⟨trivial, _, rfl, ?_⟩, rfl⟩
    cases oracle next <;> simp
  | vecNew => exact ⟨_, _, rfl, ⟨⟨Nat.zero_le _, Nat.zero_le _⟩, rfl⟩, rfl⟩
  | sharedClone _ | memReplace _ _ | memSwap _ _ =>
    exact ⟨_, _, rfl, ⟨trivial, rfl⟩, rfl⟩

theorem wp_sound {op : Call α} {Q : Reply α → Prop} (h : wp op Q) (oracle : Oracle) (next : Nat) :
    ∃ r n, run oracle next op = some (r, n) ∧ Q r := by
  obtain ⟨r, n, runOk, post, _⟩ := run_spec h.1 oracle next
  exact ⟨r, n, runOk, h.2 r post⟩

/-- Each location contains the whole mutable root at this boundary.
    Projected element and range loans need their own reassembly proof. -/
inductive Slot (α : Type) where
  | value (x : α)
  | vector (v : Vec α)
  | slice (xs : List α)

def inputs : Call α → List (Slot α)
  | .vecTryReserve v _ _ | .vecPush v _ | .vecPop v | .vecInsert v _ _
  | .vecRemove v _ | .vecSwapRemove v _ | .vecTruncate v _ | .vecExtendFromSlice v _ =>
    [.vector v]
  | .vecReverse xs | .sliceSwap xs _ _ => [.slice xs]
  | .memReplace old _ => [.value old]
  | .memSwap x y => [.value x, .value y]
  | .vecNew | .vecCapacity _ | .boxTryNew _ | .sharedTryNew _ | .sharedClone _ => []

def writes : Reply α → List (Slot α)
  | .reserved _ v | .changed v | .popped _ v | .removed _ v => [.vector v]
  | .slice xs => [.slice xs]
  | .replaced _ x => [.value x]
  | .swapped x y => [.value x, .value y]
  | .fresh _ | .capacity _ | .allocated _ | .cloned _ => []

theorem writeCount {op : Call α} {r : Reply α} (h : Post op r) :
    (writes r).length = (inputs op).length := by
  have shape := h.2
  cases op <;> simp only at shape
  all_goals
    first
    | subst r
    | obtain ⟨_, _, rfl, _⟩ := shape
    | obtain ⟨_, _, rfl⟩ := shape
    | obtain ⟨_, _, _, _, rfl, _⟩ := shape
    | obtain ⟨_, _, _, _, rfl⟩ := shape
    | obtain ⟨_, rfl, _⟩ := shape
    rfl

abbrev Frame (α : Type) := Nat → Slot α

def restore (old : Frame α) : List Nat → List (Slot α) → Frame α
  | dst :: ds, v :: vs => fun i => if i = dst then v else restore old ds vs i
  | _, _ => old

theorem unchanged (old : Frame α) {ds : List Nat} (vs : List (Slot α)) {i : Nat}
    (outside : i ∉ ds) : restore old ds vs i = old i := by
  induction ds generalizing vs with
  | nil => rfl
  | cons d ds ih =>
    cases vs with
    | nil => rfl
    | cons v vs =>
      simp only [List.mem_cons, not_or] at outside
      exact (if_neg outside.1).trans (ih vs outside.2)

theorem restored (old : Frame α) {ds : List Nat} {vs : List (Slot α)}
    (sep : ds.Nodup) (arity : ds.length = vs.length) :
    ds.map (restore old ds vs) = vs := by
  induction ds generalizing vs with
  | nil => simpa using arity.symm
  | cons d ds ih =>
    cases vs with
    | nil => contradiction
    | cons v vs =>
      obtain ⟨fresh, distinct⟩ := List.nodup_cons.mp sep
      have tail := ih distinct (Nat.succ.inj arity)
      rw [List.map_cons]
      simp only [restore, if_true, List.cons.injEq, true_and]
      refine Eq.trans (List.map_congr_left ?_) tail
      intro i hi
      exact if_neg (fun eq : i = d => fresh (eq ▸ hi))

/-- Apply the in-out rule to all distinct whole-location loans. Only the
    supplied roots change and each receives the corresponding output.
    A failed allocation also restores the roots. -/
theorem framed {op : Call α} {Q : Reply α → Prop} (h : wp op Q)
    (oracle : Oracle) (next : Nat) (old : Frame α) {ds : List Nat}
    (sep : ds.Nodup) (binding : ds.map old = inputs op) :
    ∃ r n, run oracle next op = some (r, n) ∧ n = next + draws op ∧
      Post op r ∧ Q r ∧ ds.map (restore old ds (writes r)) = writes r ∧
      ∀ i, i ∉ ds → restore old ds (writes r) i = old i := by
  obtain ⟨r, n, step, post, cursor⟩ := run_spec h.1 oracle next
  have arity : ds.length = (writes r).length := by
    rw [writeCount post, ← binding, List.length_map]
  exact ⟨r, n, step, cursor, post, h.2 r post, restored old sep arity,
    fun _ hi => unchanged old _ hi⟩

/-- The push only needs the lower bound afforded by a successful
    reservation. A refusal must restore the original vector, capacity
    included. This rule uses neither a concrete oracle nor a layout. -/
def afterReserve (v : Vec α) (x : α) : Reply α → Prop
  | .reserved false w => w = v
  | .reserved true w =>
    rules2Wp (.vecPush w x) (fun r => ∃ u, r = .changed u ∧ u.Wf ∧ u.elems = v.elems ++ [x])
  | _ => False

theorem reservePush {v : Vec α} (wf : v.Wf) (x : α) (stride : Nat) :
    rules2Wp (.vecTryReserve v 1 stride) (afterReserve v x) := by
  refine ⟨rfl, ⟨wf, by decide⟩, ?_⟩
  intro r fact
  obtain ⟨valid, ok, w, rfl, contents, enough, refused⟩ := fact
  cases ok with
  | false =>
    change w = v
    have capacity := refused rfl
    cases v
    cases w
    simp_all
  | true =>
    have room : w.elems.length < w.cap := by rw [contents]; exact enough rfl
    refine ⟨rfl, ⟨valid, room⟩, ?_⟩
    intro result post
    obtain ⟨good, rfl⟩ := post
    exact ⟨_, rfl, good, by simp [contents]⟩

def tryAppend (o : Oracle) (k stride : Nat) (v : Vec α) (x : α) :
    Option (Bool × Vec α × Nat) := do
  let (.reserved ok w, next) ← run o k (.vecTryReserve v 1 stride) | none
  if !ok then return (false, w, next)
  let (.changed u, final) ← run o next (.vecPush w x) | none
  return (true, u, final)

theorem tryAppend_spec {v : Vec α} (wf : v.Wf) (x : α) (o : Oracle) (k stride : Nat) :
    ∃ ok w, tryAppend o k stride v x = some (ok, w, k + draws (.vecTryReserve v 1 stride)) ∧
      w.Wf ∧ (ok = true → w.elems = v.elems ++ [x]) ∧ (ok = false → w = v) := by
  have vc := (reservePush wf x stride).2
  obtain ⟨r, n, first, fact, cursor⟩ := run_spec vc.1 o k
  have branched := vc.2 r fact
  obtain ⟨_, ok, w, rfl, _⟩ := fact
  subst n
  cases ok with
  | false =>
    change w = v at branched
    subst w
    exact ⟨false, v, by simp [tryAppend, first], wf, by simp, by simp⟩
  | true =>
    change rules2Wp (.vecPush w x) _ at branched
    obtain ⟨r, n, second, post, final⟩ :=
      run_spec branched.2.1 o (k + draws (.vecTryReserve v 1 stride))
    obtain ⟨u, rfl, wf', eq⟩ := branched.2.2 r post
    subst n
    exact ⟨true, u, by simp [tryAppend, first, second]; rfl, wf', by simp [eq], by simp⟩

-- Even with two writes, swapping an index with itself is the identity.
theorem swapSelf {xs : List α} {i : Nat} (hi : i < xs.length) (o : Oracle) (k : Nat) :
    run o k (.sliceSwap xs i i) = some (.slice xs, k) := by
  simp [run, hi, List.set_getElem_self]

-- Controls for claims that would drop a required branch or a bounds check.
example (x : α) : ¬ rules2Wp (.sharedTryNew x) (fun r => r = .allocated (some x)) := by
  intro h
  obtain ⟨_, _, step, rfl⟩ := wp_sound h.2 (fun _ => false) 0
  simp [run] at step

example (v : Vec α) (stride : Nat) :
    ¬ rules2Wp (.vecTryReserve v 1 stride) (fun r => ∃ w, r = .reserved true w) := by
  intro h
  obtain ⟨_, bad⟩ := h.2.2 (.reserved false v)
    ⟨h.2.1.1, false, v, rfl, rfl, by simp, by simp⟩
  simp at bad

example (v : Vec α) (x : α) (full : v.elems.length = v.cap) :
    ¬ wp (.vecPush v x) (fun _ => True) := by
  intro h
  exact (Nat.lt_irrefl v.cap) (full ▸ h.1.2)

example (xs : List α) (i : Nat) (o : Oracle) (k : Nat) :
    run o k (.sliceSwap xs i xs.length) = none := by
  by_cases hi : i < xs.length <;> simp [run, hi]

example (v : Vec α) : ¬ rules2Wp (.vecPop v) (fun _ => True) := by
  intro h
  exact Bool.false_ne_true h.1

-- An oversized request does not consume an answer. An actual refusal
-- advances exactly one step. A successful growth may double capacity.
example (o : Oracle) :
    run o 4 (.vecTryReserve ⟨[7], 1⟩ usizeMax 1) = some (.reserved false ⟨[7], 1⟩, 4) := rfl
example (o : Oracle) :
    run o 4 (.vecTryReserve ⟨[7], 2⟩ 1 1) = some (.reserved true ⟨[7], 2⟩, 4) := rfl
example : tryAppend (fun _ => false) 4 8 ⟨[7], 1⟩ 9 = some (false, ⟨[7], 1⟩, 5) := rfl
example : tryAppend (fun _ => true) 0 8 ⟨[7, 8], 2⟩ 9 = some (true, ⟨[7, 8, 9], 4⟩, 1) := rfl
example : tryAppend (fun _ => true) 0 0 ⟨[7], 1⟩ 9 = some (false, ⟨[7], 1⟩, 0) := rfl

end Makoto.S1.Heap
