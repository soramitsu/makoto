import LocalOutputBuffer

/-!
Check handle selection for each observed stdio operation. Handles 0
and 1 belong to stderr and stdout. A temporary handle may open a
different path after close. The proof compares the small live table
with the history of opens and closes on each handle independently.
-/
namespace NativeProof.LocalOutputRoute

def opcode (n : Nat) := n % 4
def tag (n : Nat) := n / 4 % 256
def handle (n : Nat) := n / 1024

def writes (ns : List Nat) :=
  ns.filterMap fun n => if opcode n = 2 then some (tag n) else none

-- Temporary tags P, L and T name plain.search, lookup.log and transfer.log.
def paths : List Nat := [80, 76, 84]

structure State where
  live : List (Nat × Nat)
  used : List Nat

def initial : State := ⟨[(0,65),(1,82)], []⟩

-- The driver removes transfer.log before the first append. The other
-- two files must be truncated on first open and appended to thereafter.
def step (s : State) (n : Nat) : Option State :=
  if opcode n < 2 then
    if 2 ≤ handle n ∧ tag n ∈ paths ∧
        (opcode n = 1 ↔ tag n = 84 ∨ tag n ∈ s.used) ∧
        (∀ p ∈ s.live, p.1 ≠ handle n ∧ p.2 ≠ tag n) then
      some ⟨(handle n, tag n) :: s.live, s.used.insert (tag n)⟩
    else none
  else if opcode n = 2 then
    if (handle n, tag n) ∈ s.live then some s else none
  else if 2 ≤ handle n ∧ (handle n, tag n) ∈ s.live then
    some {s with live := s.live.filter (fun p => p.1 != handle n)}
  else none

def run (s : State) : List Nat → Option State
  | [] => some s
  | n :: ns => (step s n).bind fun t => run t ns

def finished (s : State) : Bool :=
  decide (s.live = initial.live ∧ ∀ d ∈ paths, d ∈ s.used)

def check (ns : List Nat) : Bool :=
  match run initial ns with
  | none => false
  | some s => finished s

theorem run_append (s : State) (xs ys : List Nat) :
    run s (xs ++ ys) = (run s xs).bind (fun t => run t ys) := by
  induction xs generalizing s with
  | nil => rfl
  | cons n ns ih =>
    cases eq : step s n <;> simp [run, eq, ih]

-- The last lifecycle operation on a slot determines its current path.
def fixed (h : Nat) : Option Nat :=
  if h = 0 then some 65 else if h = 1 then some 82 else none

def advance (h : Nat) (old : Option Nat) (n : Nat) : Option Nat :=
  if opcode n < 2 then (if h = handle n then some (tag n) else old)
  else if opcode n = 2 then old
  else if h = handle n then none else old

def binding (ns : List Nat) (h : Nat) := ns.foldl (advance h) (fixed h)

def opened (ns : List Nat) (d : Nat) :=
  ∃ n ∈ ns, opcode n < 2 ∧ tag n = d

def Legal (ns : List Nat) (n : Nat) :=
  if opcode n < 2 then
    2 ≤ handle n ∧ tag n ∈ paths ∧
    (opcode n = 1 ↔ tag n = 84 ∨ opened ns (tag n)) ∧
    binding ns (handle n) = none ∧ ∀ h, binding ns h ≠ some (tag n)
  else
    binding ns (handle n) = some (tag n) ∧ (opcode n = 3 → 2 ≤ handle n)

private structure Tracks (ns : List Nat) (s : State) : Prop where
  live : ∀ h d, (h,d) ∈ s.live ↔ binding ns h = some d
  unique : ∀ h k d, (h,d) ∈ s.live → (k,d) ∈ s.live → h = k
  used : ∀ d, d ∈ s.used ↔ opened ns d

private theorem start : Tracks [] initial := by
  constructor
  · intro h d
    simp [initial, binding, fixed]
    split <;> simp_all [eq_comm]
  · simp only [initial, List.mem_cons, List.not_mem_nil, Prod.mk.injEq]
    grind
  · simp [initial, opened]

private theorem next (xs : List Nat) (h n : Nat) :
    binding (xs ++ [n]) h = advance h (binding xs h) n := by
  simp [binding]

private theorem seen (xs : List Nat) (d n : Nat) :
    opened (xs ++ [n]) d ↔ opened xs d ∨ opcode n < 2 ∧ tag n = d := by
  simp [opened, or_and_right, exists_or]

private theorem preserve {xs : List Nat} {s t : State} {n : Nat}
    (ok : Tracks xs s) (pass : step s n = some t) :
    Legal xs n ∧ Tracks (xs ++ [n]) t := by
  unfold step at pass
  split at pass
  · rename_i opening
    split at pass
    · rename_i pre
      cases pass
      obtain ⟨dynamic, path, mode, free⟩ := pre
      have vacant : binding xs (handle n) = none := by
        cases eq : binding xs (handle n) with
        | none => rfl
        | some d => exact ((free _ ((ok.live _ _).mpr eq)).1 rfl).elim
      have fresh : ∀ h, binding xs h ≠ some (tag n) :=
        fun h eq => (free _ ((ok.live _ _).mpr eq)).2 rfl
      rw [ok.used] at mode
      refine ⟨by rw [Legal, if_pos opening]; exact ⟨dynamic, path, mode, vacant, fresh⟩, ?_⟩
      constructor
      · intro h d
        by_cases eq : h = handle n <;>
          simp [next, advance, opening, eq, ok.live, vacant, eq_comm]
      · intro h k d left right
        simp only [List.mem_cons, Prod.mk.injEq] at left right
        rcases left with ⟨a,b⟩ | u <;> rcases right with ⟨c,e⟩ | v
        · exact a.trans c.symm
        · exact ((free _ v).2 b).elim
        · exact ((free _ u).2 e).elim
        · exact ok.unique _ _ _ u v
      · intro d
        simp [seen, opening, ok.used, or_comm, eq_comm]
    · contradiction
  · rename_i later
    have unchanged : ∀ d, d ∈ s.used ↔ opened (xs ++ [n]) d := by
      intro d
      simp [seen, later, ok.used]
    split at pass
    · rename_i writing
      split at pass
      · rename_i used
        cases pass
        refine ⟨?_, ⟨?_, ok.unique, unchanged⟩⟩
        · simp [Legal, writing, (ok.live _ _).mp used]
        · intro h d
          simp [next, advance, writing, ok.live]
      · contradiction
    · rename_i closing
      split at pass
      · rename_i close
        cases pass
        refine ⟨?_, ⟨?_, ?_, unchanged⟩⟩
        · rw [Legal, if_neg later]
          exact ⟨(ok.live _ _).mp close.2, fun _ => close.1⟩
        · intro h d
          by_cases eq : h = handle n <;>
            simp [next, advance, later, closing, eq, ok.live]
        · intro h k d a b
          exact ok.unique h k d (List.mem_filter.mp a).1 (List.mem_filter.mp b).1
      · contradiction

private theorem extend {xs ys : List Nat} {s t : State} (ok : Tracks xs s)
    (ran : run s ys = some t) : Tracks (xs ++ ys) t := by
  induction ys generalizing xs s with
  | nil =>
    cases ran
    simpa using ok
  | cons n ns ih =>
    obtain ⟨u,pass,rest⟩ := Option.bind_eq_some_iff.mp ran
    simpa using ih (preserve ok pass).2 rest

private theorem tracks {xs : List Nat} {s : State} (ran : run initial xs = some s) :
    Tracks xs s := extend start ran

structure Verified (ns : List Nat) : Prop where
  injective : ∀ pre post, ns = pre ++ post → ∀ h k d,
    binding pre h = some d → binding pre k = some d → h = k
  legal : ∀ pre n post, ns = pre ++ n :: post → Legal pre n
  complete : ∀ d ∈ paths, opened ns d
  closed : ∀ h, binding ns h = fixed h

theorem verify {ns : List Nat} (ok : check ns = true) : Verified ns := by
  unfold check at ok
  split at ok
  · contradiction
  · rename_i s ran
    obtain ⟨done, all⟩ := of_decide_eq_true ok
    have final := tracks ran
    constructor
    · intro pre post eq h k d a b
      rw [eq, run_append] at ran
      obtain ⟨t,before,_⟩ := Option.bind_eq_some_iff.mp ran
      have live := tracks before
      exact live.unique h k d ((live.live _ _).mpr a) ((live.live _ _).mpr b)
    · intro pre n post eq
      rw [eq, run_append] at ran
      obtain ⟨t,before,nextStep⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨u,pass,_⟩ := Option.bind_eq_some_iff.mp nextStep
      exact (preserve (tracks before) pass).1
    · exact fun d mem => (final.used d).mp (all d mem)
    · intro h
      cases eq : binding ns h with
      | none =>
        cases old : fixed h with
        | none => rfl
        | some d =>
          have mem := (start.live h d).mpr old
          rw [← done, final.live, eq] at mem
          contradiction
      | some d =>
        have mem := (final.live _ _).mpr eq
        rw [done] at mem
        exact ((start.live _ _).mp mem).symm

theorem routed {ns pre post : List Nat} {n : Nat} (ok : Verified ns)
    (here : ns = pre ++ n :: post) (write : opcode n = 2) :
    binding pre (handle n) = some (tag n) ∧
    ∀ h, binding pre h = some (tag n) → h = handle n := by
  have legal := ok.legal _ _ _ here
  rw [Legal, if_neg (by omega)] at legal
  exact ⟨legal.1, fun h mem => ok.injective pre _ here h _ _ mem legal.1⟩

theorem afterClose (pre : List Nat) (n : Nat) (close : opcode n = 3) :
    binding (pre ++ [n]) (handle n) = none := by
  simp [next, advance, close]

theorem afterOpen (pre : List Nat) (n : Nat) (openedHere : opcode n < 2) :
    binding (pre ++ [n]) (handle n) = some (tag n) := by
  simp [next, advance, openedHere]

private def word (op d h : Nat) := op + 4 * (d + 256*h)

theorem controls :
    let p := word 0 80 2
    let l := word 0 76 2
    let t := word 1 84 2
    let w := word 2 80 2
    let c := word 3 80 2
    let rest := [l, word 3 76 2, t, word 3 84 2]
    let good := [p,w,c] ++ rest
    check (word 2 65 0 :: word 2 82 1 :: good ++ [word 1 80 2,c]) = true ∧
    check (word 2 82 0 :: good) = false ∧
    check (word 3 65 0 :: good) = false ∧
    check (word 0 80 0 :: good.tail) = false ∧
    (run initial [p,l]).isNone ∧
    (run initial [p,word 1 80 3]).isNone ∧
    check (word 1 80 2 :: good.tail) = false ∧
    check (good ++ [p,c]) = false ∧
    check ([p,w,c,l,w,word 3 76 2,t,word 3 84 2]) = false ∧
    check ([p,w,word 3 76 2] ++ rest) = false ∧
    check ([p,c,w] ++ rest) = false ∧
    check ([p,w] ++ rest) = false ∧
    check ([p,w,c]) = false ∧
    check (good ++ [word 1 84 2]) = false := by decide +kernel

run_cmd do
  checkNativeProofAxioms ``run_append
  checkNativeProofAxioms ``verify
  checkNativeProofAxioms ``routed
  checkNativeProofAxioms ``afterClose
  checkNativeProofAxioms ``afterOpen
  checkNativeProofAxioms ``controls

end NativeProof.LocalOutputRoute
