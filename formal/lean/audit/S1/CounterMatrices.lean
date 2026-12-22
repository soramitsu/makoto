import CounterEvidence

/-! Counterexample coverage for arbitrary finite normalized arithmetic graphs.
    The executable graph checker recomputes the branches. Prefix hints have
    no proof authority. Refutation comes from the receipt for these same
    serialized integer rows. -/
namespace Makoto.S1.Counter.Matrices

open NativeProof ScalarNodes
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

structure Problem where
  graph : Scheduler.Graph
  positive : List Nat
  claim : Nat

def Problem.roots (p : Problem) := p.positive.map (·,true) ++ [(p.claim,false)]

def Problem.ordered (p : Problem) :=
  p.graph.zipIdx.all (fun (n,i) => (refs n).all (· < i)) &&
  (p.claim::p.positive).all (· < p.graph.length)

def atom (xs : List Int) (r : Row) := decide (0 ≤ value r xs)

/-- Truth by evaluation of earlier nodes. No external Boolean assignment. -/
def eval (xs : List Int) (g : Scheduler.Graph) (i : Nat) : Bool :=
  match g[i]? with
  | none => false
  | some n => meaning (atom xs) (fun j => if j < i then eval xs g j else false) n
termination_by i

theorem evaluated (xs : List Int) (p : Problem) (ok : p.ordered = true) :
    valid (atom xs) (eval xs p.graph) p.graph := by
  intro i n atIndex
  have past : ∀ j ∈ refs n, j < i := by
    have all := (Bool.and_eq_true_iff.mp ok).1
    have earlier := List.all_eq_true.mp all (n,i) (List.mk_mem_zipIdx_iff_getElem?.mpr atIndex)
    intro j hj
    exact of_decide_eq_true (List.all_eq_true.mp earlier j hj)
  rw [eval, atIndex]
  cases n <;> simp_all [meaning,refs]

def encode (width : Nat) (r : Row) := (List.range (width+1)).map r

def serialize (width : Nat) (raw : Branches) : List (List (List Int)) :=
  if raw.isEmpty then [[-1 :: List.replicate width 0]]
  else raw.map (List.map (encode width))

private theorem copy (width : Nat) (r : Row) (j : Nat) (small : j ≤ width) :
    (encode width r)[j]?.getD 0 = r j := by
  simp [encode,Nat.lt_succ_of_le small]

private theorem sameDot (width : Nat) (r : Row) (xs : List Int) (i : Nat)
    (small : i + xs.length ≤ width+1) :
    dot (fun j => (encode width r)[j]?.getD 0) i xs = dot r i xs := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons] at small
    simp only [dot,copy width r i (by omega),ih (i+1) (by omega)]

theorem serialized (raw : Branches) (g : Evidence.Input) (xs : List Int)
    (width : xs.length = g.width) (same : g.signed = serialize g.width raw)
    (cover : Covered xs raw) : Covered xs g.rows := by
  obtain ⟨branch,mem,passes⟩ := cover
  have nonempty : raw.isEmpty = false := by cases raw <;> simp_all
  unfold Evidence.Input.rows
  rw [same,serialize,nonempty]
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine ⟨_,List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨branch,mem,rfl⟩,rfl⟩,?_⟩
  intro row hr
  obtain ⟨vals,hvals,rfl⟩ := List.mem_map.mp hr
  obtain ⟨r,inside,rfl⟩ := List.mem_map.mp hvals
  simp only [value, copy g.width r 0 (Nat.zero_le _), sameDot g.width r xs 1 (by omega)]
  exact passes r inside

def direct (p : Problem) (g : Evidence.Input) (fuel : Nat) (h : Scheduler.Hints) : Bool :=
  p.ordered && match Scheduler.beginRun p.graph p.roots .disabled h g.width fuel with
    | .complete raw => decide (g.signed = serialize g.width raw)
    | _ => false

def Entails (p : Problem) (width : Nat) : Prop :=
  ∀ xs : List Int, xs.length = width →
    (∀ i ∈ p.positive, eval xs p.graph i = true) → eval xs p.graph p.claim = true

theorem sound (p : Problem) (g : Evidence.Input) (fuel : Nat) (h : Scheduler.Hints)
    (ok : direct p g fuel h = true)
    (refute : ∀ xs : List Int, xs.length = g.width → TranslateRoots.Refutes xs g.rows) :
    Entails p g.width := by
  intro xs width holds
  obtain ⟨order,ok⟩ := Bool.and_eq_true_iff.mp ok
  cases hc : eval xs p.graph p.claim with
  | true => rfl
  | false =>
    have roots : ∀ i b, (i,b) ∈ p.roots → eval xs p.graph i = b := by
      intro i b mem
      simp [Problem.roots] at mem
      rcases mem with ⟨_,hi,rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact holds _ hi
      · exact hc
    cases ran : Scheduler.beginRun p.graph p.roots .disabled h g.width fuel with
    | rejected | unfinished => simp [ran] at ok
    | complete raw =>
      have same : g.signed = serialize g.width raw := by simpa [ran] using ok
      have cover := Scheduler.from_roots _ _ _ _ _ _ _ _ (evaluated xs p order) roots raw ran
      obtain ⟨b,member,passes⟩ := serialized raw g xs width same cover
      exact False.elim (refute xs width b member passes)

theorem receipt (p : Problem) (g : Evidence.Input) (fuel : Nat) (h : Scheduler.Hints)
    (base : NativeProof.EvidenceReplay.Bytes) (r : CoreVC.Native.Receipt)
    (ok : direct p g fuel h = true) (accepted : Evidence.one base g r = true) :
    Entails p g.width :=
  sound p g fuel h ok (Evidence.replayed accepted).2.2

/-- A verified record equality permits transporting a literal length through a
    fixed projection. Reflexivity covers a direct positive length fact. -/
def bound (i n : Nat) (strict : Bool) :=
  decide (i + (if strict then 1 else 0) ≤ n)

theorem selected {α β : Type} (project : α → List β) (a b : α) (i n : Nat)
    (strict : Bool) (equal : a = b) (len : (project b).length = n)
    (ok : bound i n strict = true) :
    if strict then (i : Int) < (project a).length else (i : Int) ≤ (project a).length := by
  rw [equal,len]
  cases strict <;> simp [bound] at * <;> omega

/-- The side condition used for a prepared positive slice is sufficient for
    the drop/take operation on every list with the selected length. -/
theorem prepared {α : Type} (src : List α) (lo hi n : Int)
    (len : (src.length : Int) = n) (sides : 0 ≤ lo ∧ lo < hi ∧ hi ≤ n) :
    (0 : Int) < ((src.drop lo.toNat).take (hi-lo).toNat).length := by
  simp only [List.length_take,List.length_drop]
  omega

#print axioms receipt
#print axioms selected
#print axioms prepared
end Makoto.S1.Counter.Matrices

