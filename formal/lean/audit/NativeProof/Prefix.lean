import Init.Omega.IntList
import audit.NativeProof.Logic
import audit.NativeProof.WorklistFork
import audit.NativeProof.PrefixSource

namespace NativeProof.Prefix

open NativeProof.Worklist
inductive Reason where | opposite | finished | selected | difference

def emits (e : Effects) : Reason → Bool
  | .opposite => e.opposite | .finished => e.finished
  | .selected => e.selected | .difference => e.difference

def mark (e : Effects) (v : Bool) := if e.flipMark then !v else v

def render (e : Effects) (r : Row) (polarity : Bool) : Row :=
  if (if e.flipRow then !polarity else polarity) then r else fun
  | 0 => e.negBias - r 0
  | j+1 => -(r (j+1))

theorem recorded_exact (r : Row) (xs : List Int) (p : Bool) :
    0 ≤ value (render actual r (mark actual p)) xs ↔ decide (0 ≤ value r xs) = p := by
  cases p
  · change 0 ≤ value (negateRow r) xs ↔ _
    rw [negate_value]; simp; omega
  · change 0 ≤ value r xs ↔ _
    simp

abbrev Marks := List (Row × Bool)
def Ready (xs : List Int) (rs : Marks) : Prop :=
  ∀ r p, (r,p) ∈ rs → decide (0 ≤ value r xs) = p

def materialize (e : Effects) (rs : Marks) := rs.map (fun (r,p) => render e r (mark e p))

theorem materialize_exact (xs : List Int) (rs : Marks) :
    Passes xs (materialize actual rs) ↔ Ready xs rs := by
  constructor
  · intro h r p member
    exact (recorded_exact r xs p).mp (h _ (List.mem_map.mpr ⟨(r,p),member,rfl⟩))
  · intro h row member
    obtain ⟨⟨r,p⟩,original,rfl⟩ := List.mem_map.mp member
    exact (recorded_exact r xs p).mpr (h r p original)

theorem prefix_kept (why : Reason) : emits actual why = true := by cases why <;> rfl

/-- Successful execution trace: steps may be scheduled in any order and a
case can stop with its current prefix at any of the four source exits.
A checked-negation overflow, a missing queued assignment or a resource stop
has no successful result. -/
inductive Plan (α : Type) where
  | halt (why : Reason)
  | fail
  | atom (id : α) (r : Row) (next : Plan α)
  | gate (g : Gate α) (next : Plan α)
  | fork (id : α) (first : Bool) (one other : Plan α)

def run [DecidableEq α] (e : Effects) : Plan α → Known α → Marks → Option Branches
  | .halt why, _, rs => some (if emits e why then [materialize e rs] else [])
  | .fail, _, _ => none
  | .atom id r next, s, rs => do
    let p ← s id
    run e next s (rs ++ [(r,p)])
  | .gate g next, s, rs => match step s g with
    | none => some []
    | some t => run e next t rs
  | .fork id first one other, s, rs => do
    let (p,q) := forkValues (s id) first
    let left ← run e one (write s id p) rs
    let right ← run e other (write s id q) rs
    pure (left ++ right)

def Interprets (m : α → Bool) (xs : List Int) : Plan α → Prop
  | .halt _ | .fail => True
  | .atom id r next => m id = decide (0 ≤ value r xs) ∧ Interprets m xs next
  | .gate g next => Models m g ∧ Interprets m xs next
  | .fork _ _ one other => Interprets m xs one ∧ Interprets m xs other

theorem fork_agrees [DecidableEq α] (s : Known α) (m : α → Bool) (id : α) (first : Bool)
    (h : Agrees s m) : Agrees (write s id (forkValues (s id) first).1) m ∨
      Agrees (write s id (forkValues (s id) first).2) m := by
  obtain ⟨k,member,good⟩ := leaves_cover s m (.fork id first .emit .emit) h (by trivial)
  simp [Leaves] at member
  rcases member with rfl | rfl
  · exact Or.inl good
  · exact Or.inr good

/-- The real short-circuit tests, including producer-selected or replayed
cuts and the difference cycle heuristic, need no semantic assumption. A
satisfying valuation still satisfies one of the actual emitted matrices. -/
theorem model_survives [DecidableEq α] (plan : Plan α) (s : Known α) (rs : Marks)
    (m : α → Bool) (xs : List Int) (out : Branches)
    (consistent : Agrees s m) (ready : Ready xs rs) (meaning : Interprets m xs plan)
    (done : run actual plan s rs = some out) : Covered xs out := by
  induction plan generalizing s rs out with
  | halt why =>
    simp only [run, prefix_kept, ↓reduceIte, Option.some.injEq] at done
    subst out
    exact ⟨_,by simp, (materialize_exact xs rs).mpr ready⟩
  | fail => cases done
  | atom id r next ih =>
    cases known : s id with
    | none => simp [run,known] at done
    | some p =>
      have agrees := consistent id
      have fact : decide (0 ≤ value r xs) = p := by
        have : p = m id := by simpa [known,allowed] using agrees
        exact meaning.1.symm.trans this.symm
      refine ih s (rs ++ [(r,p)]) out consistent ?_ meaning.2 ?_
      · intro x b member
        rcases List.mem_append.mp member with old | fresh
        · exact ready x b old
        · have eq : (x,b) = (r,p) := by simpa using fresh
          cases eq; exact fact
      · simpa [run,known] using done
  | gate g next ih =>
    obtain ⟨t,ok,valid⟩ := step_sound s m g consistent meaning.1
    exact ih t rs out valid ready meaning.2 (by simpa [run,ok] using done)
  | fork id first one other leftIH rightIH =>
    cases l : run actual one (write s id (forkValues (s id) first).1) rs with
    | none => simp [run,l] at done
    | some left =>
      cases r : run actual other (write s id (forkValues (s id) first).2) rs with
      | none => simp [run,l,r] at done
      | some right =>
        have output : left ++ right = out := by simpa [run,l,r] using done
        subst out
        rcases fork_agrees s m id first consistent with good | good
        · obtain ⟨b,mem,pass⟩ := leftIH _ rs left good ready meaning.1 l
          exact ⟨b,List.mem_append_left _ mem,pass⟩
        · obtain ⟨b,mem,pass⟩ := rightIH _ rs right good ready meaning.2 r
          exact ⟨b,List.mem_append_right _ mem,pass⟩

/-- Constants and requested root polarities use the same case assignment.
Repeated identifiers are allowed. An inconsistent repeat makes the initial
counterexample impossible before queue traversal starts. -/
def seedRoots [DecidableEq α] : List (α × Bool) → Known α → Option (Known α)
  | [], s => some s
  | (id,p)::rest,s => match s id with
    | none => seedRoots rest (write s id (some p))
    | some old => if old = p then seedRoots rest s else none

theorem seedRoots_agrees [DecidableEq α] (roots : List (α × Bool)) (s : Known α) (m : α → Bool)
    (agree : Agrees s m) (facts : ∀ id p, (id,p) ∈ roots → m id = p) :
    ∃ t, seedRoots roots s = some t ∧ Agrees t m := by
  induction roots generalizing s with
  | nil => exact ⟨s,rfl,agree⟩
  | cons x rest ih =>
    obtain ⟨id,p⟩ := x
    have hp : m id = p := facts id p (by simp)
    have tail j q (h : (j,q) ∈ rest) := facts j q (List.mem_cons_of_mem _ h)
    cases old : s id with
    | none =>
      have updated : Agrees (write s id (some p)) m := by
        intro j
        by_cases he : j = id
        · subst j; simp [write,hp,allowed]
        · simpa [write,he] using agree j
      simpa [seedRoots,old] using ih _ updated tail
    | some q =>
      have qeq : q = p := by simpa [old,allowed,hp] using agree id
      simpa [seedRoots,old,qeq] using ih s agree tail

def expansion [DecidableEq α] (roots : List (α × Bool)) (plan : Plan α) : Option Branches :=
  match seedRoots roots (fun _ => none) with
  | none => some []
  | some s => run actual plan s []

theorem from_roots [DecidableEq α] (roots : List (α × Bool)) (plan : Plan α)
    (xs : List Int) (m : α → Bool) (out : Branches)
    (facts : ∀ id p, (id,p) ∈ roots → m id = p) (meaning : Interprets m xs plan)
    (done : expansion roots plan = some out) : Covered xs out := by
  obtain ⟨s,hs,good⟩ := seedRoots_agrees roots (fun _ => none) m (by simp [Agrees,allowed]) facts
  exact model_survives plan s [] m xs out good (by simp [Ready]) meaning (by simpa [expansion,hs] using done)

/-- An empty expansion can be replaced by the verifier's negative sentinel
only after model coverage excludes all satisfying assignments. -/
theorem empty_impossible [DecidableEq α] (plan : Plan α) (s : Known α) (rs : Marks)
    (m : α → Bool) (xs : List Int) (hs : Agrees s m) (ready : Ready xs rs)
    (meaning : Interprets m xs plan) : run actual plan s rs ≠ some [] := by
  intro done
  obtain ⟨r,h,_⟩ := model_survives plan s rs m xs [] hs ready meaning done
  simp at h

def rowOf (cells : List Int) : Row := fun k => cells[k]?.getD 0

private theorem shift_dot (head : Int) (tail : List Int) (xs : List Int) (col : Nat) :
    dot (rowOf (head::tail)) (col+1) xs = dot (rowOf tail) col xs := by
  induction xs generalizing col with
  | nil => rfl
  | cons x xs ih =>
    simp only [dot]
    rw [ih (col+1)]
    rfl

def total (r v : Row) (cols : List Nat) := (cols.map fun c => r c * v c).sum

private theorem map_dot (r v : Row) (cols : List Nat) :
    dot (rowOf (cols.map r)) 0 (cols.map v) = total r v cols := by
  induction cols with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.map_cons,dot]
    rw [shift_dot _ _ _ 0,ih]
    rfl

/-- Serialize the constant at zero and each coefficient at its actual
storage column, in precisely the order of the selected binders. -/
theorem serialize_value (r v : Row) (cols : List Nat) :
    value (rowOf (r 0 :: cols.map r)) (cols.map v) = r 0 + total r v cols := by
  unfold value
  rw [shift_dot _ _ _ 0, map_dot]
  rfl

theorem permuted_value (r v : Row) (xs ys : List Nat) (perm : xs.Perm ys) :
    total r v xs = total r v ys := by
  induction perm with
  | nil => rfl
  | cons x _ ih => simpa [total] using congrArg (fun z => r x*v x+z) ih
  | swap x y rest => simp [total]; omega
  | trans _ _ ih ik => exact ih.trans ik

theorem omitted_zeros (r v : Row) (keep : Nat → Bool) (cols : List Nat)
    (zero : ∀ c ∈ cols, keep c = false → r c = 0) :
    total r v (cols.filter keep) = total r v cols := by
  induction cols with
  | nil => rfl
  | cons c cs ih =>
    have tail := ih (fun i h hi => zero i (List.mem_cons_of_mem _ h) hi)
    cases k : keep c with
    | false =>
      have z := zero c (by simp) k
      simpa [total,k,z] using tail
    | true =>
      simpa [total,k] using congrArg (fun x => r c*v c+x) tail

theorem sentinel_refuses (xs : List Int) :
    ¬ Passes xs [fun j => if j = 0 then -1 else 0] := by
  intro h
  have impossible := h _ (List.mem_singleton_self _)
  have zeros : dot (fun j => if j = 0 then (-1:Int) else 0) 1 xs = 0 := by
    apply dot_zero
    intro i start _
    simp [show i ≠ 0 by omega]
  unfold value at impossible
  rw [zeros] at impossible
  simp at impossible

/-- The transformed edge for an integer inequality is valid precisely on the
complementary valuation. A difference-graph hint never substitutes for replay. -/
theorem reversed_difference (src dst cost : Int) :
    ¬ dst ≤ src + cost ↔ src ≤ dst + (-1 - cost) := by omega

theorem complement_constant_representable (c : Int) (lo : -(2^127) ≤ c) (hi : c < 2^127) :
    -(2^127) ≤ -1-c ∧ -1-c < 2^127 := by omega

/-- One Euclidean-loop assignment in the reducer retains the exact gcd. -/
theorem euclidean_update (d n : Nat) : Nat.gcd d n = Nat.gcd n (d % n) := by
  rw [Nat.gcd_comm d n, Nat.gcd_rec n d, Nat.gcd_comm (d%n) n]

theorem scan_gcd (coefficients : List Int) (prior : Nat) :
    coefficients.foldl (fun g c => Nat.gcd g c.natAbs) prior =
      Nat.gcd prior (Lean.Omega.IntList.gcd coefficients) := by
  induction coefficients generalizing prior with
  | nil => simp
  | cons c cs ih =>
    simp only [List.foldl_cons, ih, Lean.Omega.IntList.gcd_cons, Nat.gcd_assoc]

private theorem list_dot (coefficients xs : List Int) :
    dot (rowOf coefficients) 0 xs = Lean.Omega.IntList.dot coefficients xs := by
  induction xs generalizing coefficients with
  | nil => simp [dot]
  | cons x xs ih =>
    cases coefficients with
    | nil =>
      rw [dot_zero _ _ _ (by simp [rowOf])]
      rfl
    | cons c cs =>
      simp only [dot,Lean.Omega.IntList.dot_cons_cons]
      rw [shift_dot _ _ _ 0,ih]; rfl

theorem list_value (c : Int) (a xs : List Int) :
    value (rowOf (c::a)) xs = c + Lean.Omega.IntList.dot a xs := by
  unfold value
  rw [shift_dot _ _ _ 0,list_dot]
  rfl

/-- The checked cast to positive i128 uses Euclidean division for the
constant and Rust's truncating signed division for every variable coefficient. -/
theorem gcd_normalization (c : Int) (a xs : List Int)
    (positive : 0 < (Lean.Omega.IntList.gcd a : Int)) :
    0 ≤ value (rowOf (c::a)) xs ↔
      0 ≤ value (rowOf ((c/(Lean.Omega.IntList.gcd a : Int))::
            a.map (fun x => x.tdiv (Lean.Omega.IntList.gcd a : Int)))) xs := by
  let d : Int := Lean.Omega.IntList.gcd a
  have quotients : a.map (fun x => x.tdiv d) = a.map (fun x => x/d) := by
    apply List.map_congr_left
    intro x member
    exact Int.tdiv_eq_ediv_of_dvd (Lean.Omega.IntList.gcd_dvd a member)
  rw [list_value,list_value]
  change 0 ≤ c + Lean.Omega.IntList.dot a xs ↔
     0 ≤ c/d + Lean.Omega.IntList.dot (a.map (fun x => x.tdiv d)) xs
  rw [quotients]
  have divided : Lean.Omega.IntList.dot (a.map (fun x => x/d)) xs =
      Lean.Omega.IntList.dot a xs / d := Lean.Omega.IntList.dot_sdiv_left a xs (Int.dvd_refl d)
  rw [divided]
  have exactFactor := Int.ediv_mul_cancel (Lean.Omega.IntList.gcd_dvd_dot_left a xs)
  have identity : d * (Lean.Omega.IntList.dot a xs / d) = Lean.Omega.IntList.dot a xs := by
    simpa [d,Int.mul_comm] using exactFactor
  simpa only [identity] using reduce_row c d (Lean.Omega.IntList.dot a xs/d) positive

theorem extreme_divisor (c : Int) (lo : -(2^127) ≤ c) (hi : c < 2^127) :
    c / 2^127 = (if c < 0 then -1 else 0) := by
  split
  · exact Int.ediv_eq_neg_one_of_neg_of_le (by omega) (by omega)
  · exact Int.ediv_eq_zero_of_lt (by omega) hi

def concrete (rows : List (List (List Int))) : Branches := rows.map (List.map rowOf)

/-- The following matrices are the observed output of the unmodified Rust
traversal, including rows, queue order, polarity and the difference precheck. -/
theorem opposite_rejects (x : Int) : ¬ Covered [x] (concrete oppositeRows) := by
  simp [Covered,Passes,concrete,oppositeRows, rowOf,value,dot]; omega

theorem completed_exact (x y : Int) :
    Covered [x,y] (concrete finishedRows) ↔ -4+x+2*y ≥ 0 ∧ ¬3+2*x-3*y ≥ 0 := by
  simp [Covered,Passes,concrete,finishedRows,rowOf,value,dot]; omega

theorem selected_exact (x y : Int) :
    Covered [x,y] (concrete selectedRows) ↔ 0 ≤ 2+y := by
  simp [Covered,Passes,concrete,selectedRows,rowOf,value,dot]

theorem cycle_rejects (x y z u v : Int) : ¬ Covered [x,y,z,u,v] (concrete differenceRows) := by
  simp [Covered,Passes,concrete,differenceRows,rowOf,value,dot]; omega

theorem empty_cut_satisfied (xs : List Int) : Covered xs (concrete emptyCutRows) := by
  simp [Covered,Passes,concrete,emptyCutRows]

/-- A premature Bellman–Ford cutoff on a feasible difference graph emits
the actual feasible prefix. It therefore cannot supply a contradiction. -/
theorem premature_cycle_keeps_model (x y z u v : Int)
    (first : y+1 ≤ x) (second : z ≤ y) (last : 0 ≤ z) :
    Covered [x,y,z,u,v] (concrete prematureCycle) := by
  simp [Covered,Passes,concrete,prematureCycle,rowOf,value,dot]; omega

theorem dropped_runtime_case : ¬ Covered [0,0] (concrete droppedRows) := by
  simp [Covered,concrete,droppedRows]

theorem runtime_gcd_rounds_down (x y : Int) :
    0 ≤ value (rowOf [-1,2,-4]) [x,y] ↔ 0 ≤ value (rowOf (gcdRows[0]!)) [x,y] := by
  simp [gcdRows,rowOf,value,dot]; omega

theorem truncated_gcd_changes_atom :
    value (rowOf [-1,2,-4]) [0,0] < 0 ∧ 0 ≤ value (rowOf truncatedGcd) [0,0] := by
  decide

theorem runtime_projection (x y : Int) :
    Covered [x,y] (concrete projectedRows) ↔ 0 ≤ 5+2*y-3*x := by
  simp [Covered,Passes,concrete,projectedRows,rowOf,value,dot]; omega

theorem runtime_sentinel (x y : Int) : ¬ Covered [x,y] (concrete sentinelRows) := by
  simp [Covered,Passes,concrete,sentinelRows,rowOf,value,dot]

/-- Controls come from independently altered Rust source passed through the
same extraction as the real implementation. -/
theorem wrong_complement (r : Row) (v : value r [] = -1) :
    value (render offByTwo r false) [] < 0 := by
  change r 0 + 0 = -1 at v
  change -2 - r 0 + 0 < 0
  omega

theorem wrong_mark (r : Row) (v : value r [] = 0) : value (render reversedMark r (mark reversedMark true)) [] < 0 := by
  change r 0 + 0 = 0 at v
  change -1-r 0+0 < 0
  omega

theorem dropped_cut_loses_model :
    run droppedCut (.halt .selected : Plan Nat) (fun _ => none) [] = some [] ∧
    Covered [] [materialize actual []] := by
  exact ⟨rfl, [], by simp [materialize], by simp [Passes]⟩

end NativeProof.Prefix
