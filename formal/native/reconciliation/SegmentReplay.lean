import Std

/-! Composition of separately replayed AArch64 instruction sequences.
The checker must supply actual successful executions and exact checkpoint
equalities. Where the saved state omits machine fields, the local simulation
premise says precisely which one-step results must be independent of them.
This module does not implement Sail or infer state equality from a digest. -/
namespace NiuePay.SegmentReplay
set_option autoImplicit false

abbrev Addr := BitVec 64

structure View where
  pc : Addr
  sp : Addr
  nzcv : BitVec 4
  x : Fin 31 → BitVec 64
  q : Fin 32 → BitVec 128
  mem : Addr → Option (BitVec 8)

structure Machine (S : Type) where
  step : S → Option S
  view : S → View
  allowed : S → Prop

variable {S : Type} {m : Machine S}

/-- A fault is terminal. There is no transition that clears a fault. -/
def run (m : Machine S) : Nat → S → Option S
  | 0, s => some s
  | n+1, s => (m.step s).bind (run m n)

theorem runAdd (m : Machine S) (n k : Nat) (s : S) :
    run m (n+k) s = (run m n s).bind (run m k) := by
  induction n generalizing s with
  | zero => simp [run]
  | succ n ih =>
    rw [Nat.succ_add, run, run]
    cases m.step s with
    | none => rfl
    | some t => exact ih t

theorem fault {s : S} {n : Nat} (failed : run m n s = none) (k : Nat) :
    run m (n+k) s = none := by rw [runAdd, failed]; rfl

/-- The actual machine can contain different hidden state. Even on such
an input it must successfully make the same visible step and stay within
the permitted domain. This is required only along the replayed path. -/
def Local (m : Machine S) (s : S) : Prop :=
  ∀ t a, m.step s = some t → m.allowed a → m.view a = m.view s →
    ∃ b, m.step a = some b ∧ m.allowed b ∧ m.view b = m.view t

def Along (m : Machine S) (n : Nat) (s : S) : Prop :=
  ∀ i, i < n → ∀ u, run m i s = some u → Local m u

theorem transfer {s t a : S} {n : Nat}
    (ok : run m n s = some t) (along : Along m n s)
    (valid : m.allowed a) (same : m.view a = m.view s) :
    ∃ b, run m n a = some b ∧ m.allowed b ∧ m.view b = m.view t := by
  induction n generalizing s a with
  | zero =>
    have eq : s = t := Option.some.inj ok
    exact ⟨a, rfl, valid, same.trans (congrArg m.view eq)⟩
  | succ n ih =>
    rw [run] at ok
    cases h : m.step s with
    | none => simp [h] at ok
    | some u =>
      rw [h, Option.bind_some] at ok
      obtain ⟨v, actual, valid', eq⟩ := along 0 (by omega) s rfl u a h valid same
      have tail : Along m n u := by
        intro i lt z got
        apply along (i+1) (by omega) z
        rw [run, h]
        exact got
      rw [run, actual]
      exact ih ok tail valid' eq

/-- A sufficient condition for every path. The visible next-state function
must predict faults as well as success. -/
theorem visibleStep (predict : View → Option View)
    (correct : ∀ a, (m.step a).map m.view = predict (m.view a))
    (closed : ∀ a b, m.allowed a → m.step a = some b → m.allowed b)
    (n : Nat) (s : S) : Along m n s := by
  intro i lt u hit v a next valid same
  have eq : (m.step a).map m.view = some (m.view v) := by
    rw [correct, same, ← correct u, next, Option.map_some]
  cases h : m.step a with
  | none => simp [h] at eq
  | some b =>
    rw [h, Option.map_some] at eq
    exact ⟨b, rfl, closed a b valid h, Option.some.inj eq⟩

structure Segment where
  entry : View
  exit : View
  steps : Nat
  mutableByte : Addr → Prop

def Verified (m : Machine S) (p : Segment) : Prop :=
  0 < p.steps ∧ ∃ s t, m.view s = p.entry ∧ run m p.steps s = some t ∧
    m.view t = p.exit ∧ Along m p.steps s

def Joins (start : View) : List Segment → View → Prop
  | [], finish => start = finish
  | p::ps, finish => start = p.entry ∧ Joins p.exit ps finish

def total (ps : List Segment) := (ps.map Segment.steps).sum

theorem progress {ps : List Segment} (verified : ∀ p ∈ ps, Verified m p) :
    ps.length ≤ total ps := by
  induction ps with
  | nil => exact Nat.le_refl 0
  | cons p ps ih =>
    have pos := (verified p (by simp)).1
    have bound := ih (fun q h => verified q (List.mem_cons_of_mem p h))
    change ps.length + 1 ≤ p.steps + total ps
    omega

theorem execute {ps : List Segment} {s : S} {finish : View}
    (valid : m.allowed s) (joined : Joins (m.view s) ps finish)
    (verified : ∀ p ∈ ps, Verified m p) :
    ∃ t, run m (total ps) s = some t ∧ m.allowed t ∧ m.view t = finish := by
  induction ps generalizing s with
  | nil => exact ⟨s, rfl, valid, joined⟩
  | cons p ps ih =>
    obtain ⟨_, a, b, entry, ok, out, along⟩ := verified p (by simp)
    obtain ⟨first, tail⟩ := joined
    obtain ⟨u, head, allowed, same⟩ := transfer ok along valid (first.trans entry.symm)
    rw [← out, ← same] at tail
    change ∃ t, run m (p.steps + total ps) s = some t ∧ _
    rw [runAdd, head]
    exact ih allowed tail (fun q h => verified q (List.mem_cons_of_mem p h))

private theorem splitJoins {start finish : View} {left right : List Segment}
    (joined : Joins start (left ++ right) finish) :
    ∃ middle, Joins start left middle ∧ Joins middle right finish := by
  induction left generalizing start with
  | nil => exact ⟨start, rfl, joined⟩
  | cons p ps ih =>
    obtain ⟨first, tail⟩ := joined
    obtain ⟨mid, pre, post⟩ := ih tail
    exact ⟨mid, ⟨first, pre⟩, post⟩

/-- Both endpoints of any chosen segment occur at their actual offsets
in the same deterministic execution. -/
theorem checkpoint {before after : List Segment} {p : Segment} {s : S} {finish : View}
    (valid : m.allowed s) (joined : Joins (m.view s) (before ++ p::after) finish)
    (verified : ∀ q ∈ before ++ p::after, Verified m q) :
    ∃ a b, run m (total before) s = some a ∧ m.view a = p.entry ∧
      run m (total before + p.steps) s = some b ∧ m.view b = p.exit := by
  obtain ⟨mid, pre, entry, _⟩ := splitJoins joined
  obtain ⟨a, start, allowed, eq⟩ :=
    execute valid pre (fun q h => verified q (List.mem_append_left _ h))
  have ha : m.view a = p.entry := eq.trans entry
  obtain ⟨_, u, v, atU, ok, atV, along⟩ := verified p (by simp)
  obtain ⟨b, stop, _, out⟩ := transfer ok along allowed (ha.trans atU.symm)
  refine ⟨a, b, start, ha, ?_, out.trans atV⟩
  rw [runAdd, start, Option.bind_some, stop]

/-- A frame condition for observed bytes at endpoints. This says nothing
about intermediate stores that are undone before a checkpoint. -/
def Framed (p : Segment) : Prop :=
  ∀ a, ¬ p.mutableByte a → p.exit.mem a = p.entry.mem a

theorem frame {ps : List Segment} {start finish : View} (joined : Joins start ps finish)
    (framed : ∀ p ∈ ps, Framed p) {a : Addr} (fixed : ∀ p ∈ ps, ¬ p.mutableByte a) :
    finish.mem a = start.mem a := by
  induction ps generalizing start with
  | nil => rw [show start = finish from joined]
  | cons p ps ih =>
    obtain ⟨first, tail⟩ := joined
    rw [first, ih tail (fun q h => framed q (List.mem_cons_of_mem p h))
          (fun q h => fixed q (List.mem_cons_of_mem p h))]
    exact framed p (by simp) a (fixed p (by simp))

theorem replay {ps : List Segment} {s : S} {finish : View}
    (valid : m.allowed s) (joined : Joins (m.view s) ps finish)
    (verified : ∀ p ∈ ps, Verified m p) (framed : ∀ p ∈ ps, Framed p) :
    ∃ t, run m (total ps) s = some t ∧ m.allowed t ∧ m.view t = finish ∧
      ∀ a, (∀ p ∈ ps, ¬ p.mutableByte a) → (m.view t).mem a = (m.view s).mem a := by
  obtain ⟨t, ok, allowed, eq⟩ := execute valid joined verified
  refine ⟨t, ok, allowed, eq, ?_⟩
  rw [eq]
  exact fun _ => frame joined framed

theorem reject {p q : Segment} (changed : p.exit ≠ q.entry)
    (start finish : View) (ps : List Segment) : ¬Joins start (p::q::ps) finish := by
  rintro ⟨_, wrong, _⟩
  exact changed wrong

private def exampleMachine : Machine (Addr × Bool) where
  step := fun (pc, flag) => some (pc + (if flag then 8 else 4), flag)
  view := fun s => ⟨s.1, 0, 0, fun _ => 0, fun _ => 0, fun _ => none⟩
  allowed := fun _ => True

/-- Matching all saved fields is insufficient in general. Two successful
segments agree at the checkpoint, but the second run silently changed a
hidden flag. Replaying from the first start yields another PC. -/
theorem hiddenState :
    ∃ (machine : Machine (Addr × Bool)) (a b c d e : Addr × Bool),
      machine.allowed a ∧ machine.allowed c ∧
      run machine 1 a = some b ∧ run machine 1 c = some d ∧
      machine.view b = machine.view c ∧ run machine 2 a = some e ∧
      (machine.view e).pc ≠ (machine.view d).pc ∧ ¬Local machine c := by
  refine ⟨exampleMachine, (0,false), (4,false), (4,true), (12,true), (8,false),
    trivial, trivial, rfl, rfl, rfl, rfl, by decide, ?_⟩
  intro independent
  obtain ⟨v, hit, _, eq⟩ := independent (12,true) (4,false) rfl trivial rfl
  have hv : v = (8,false) := Option.some.inj hit.symm
  subst v
  exact (by decide : (8 : Addr) ≠ 12) (congrArg View.pc eq)

#print axioms runAdd
#print axioms fault
#print axioms transfer
#print axioms visibleStep
#print axioms progress
#print axioms execute
#print axioms checkpoint
#print axioms frame
#print axioms replay
#print axioms reject
#print axioms hiddenState
end NiuePay.SegmentReplay
