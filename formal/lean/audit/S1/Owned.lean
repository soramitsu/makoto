import FlowExec
import SchemaSyntax

/-! Whole-word call ownership. Each exclusive root leaves its caller during
argument binding. Check every occurrence of the root, including copies. A
shared reference can coexist with other readers of the same word. -/
namespace Makoto.S1.Owned
open Bridge

structure Actual where
  mode : Schema.ParamMode
  value : Arg
  deriving DecidableEq

-- Parse canonical unsigned decimal in the proof kernel, for both
-- argument literals and contracts. Only word literals have a bound.
def decimal (word : Bool) (s : String) : Option Nat := do
  let digits := s.toList
  guard (s == "0" || (!digits.isEmpty && digits.head? != some '0' && digits.all Char.isDigit))
  let n := digits.foldl (fun x c => 10 * x + (c.toNat - 48)) 0
  guard (!word || n < 2^32)
  return n

def decode : Schema.Arg → Option Actual
  | .Value (.Copy i) => some ⟨.Value,.reg i⟩
  | .Value (.Const (.Int text .U32)) => return ⟨.Value,.num (← decimal true text)⟩
  | .Mut ⟨i,[]⟩ => some ⟨.RefMut,.reg i⟩
  | .Shared ⟨i,[]⟩ => some ⟨.Ref,.reg i⟩
  | _ => none

private def permit (mutable : Nat → Bool) (args : List Actual) (dst : Option Nat) :
    Actual × Nat → Bool
  | (⟨.RefMut,.reg i⟩,k) => mutable i && decide (dst ≠ some i) &&
      args.zipIdx.all fun (a,j) => decide (j = k ∨ a.value ≠ .reg i)
  | (⟨.Ref,.reg i⟩,_) | (⟨.Value,.reg i⟩,_) => decide (dst ≠ some i)
  | (⟨.Value,.num n⟩,_) => decide (n < 2^32)
  | _ => false

def legal (mutable : Nat → Bool) (params : List Schema.ParamMode) (args : List Actual)
    (dst : Option Nat) : Bool :=
  decide (args.map Actual.mode = params) && args.zipIdx.all (permit mutable args dst)

-- Keep the formal slot alongside the root. Filter only after indexing,
-- so a by-value parameter between two loans does not renumber the second.
def edits (args : List Actual) : List (Nat × Nat) :=
  args.zipIdx.filterMap fun
    | (⟨.RefMut,.reg i⟩,k) => some (k,i)
    | _ => none

private def applyEdits (out : State) (es : List (Nat × Nat)) (s : State) : State :=
  es.foldl (fun t e i => if i = e.2 then out e.1 else t i) s

def restore (args : List Actual) (s out : State) : State := applyEdits out (edits args) s

def resume (args : List Actual) (dst : Option Nat) (s out : State) (v : Int) : State :=
  match dst with
  | none => restore args s out
  | some i => set (restore args s out) i v

variable {mutable : Nat → Bool} {params : List Schema.ParamMode} {args : List Actual}
    {dst : Option Nat} {k j i : Nat} {s out : State} {v : Int} {a b : Actual}

theorem modes (ok : legal mutable params args dst = true) :
    args.map Actual.mode = params :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1

theorem length_eq (ok : legal mutable params args dst = true) :
    args.length = params.length := by rw [← modes ok,List.length_map]

private theorem permitted (ok : legal mutable params args dst = true)
    (atK : args[k]? = some a) : permit mutable args dst (a,k) = true :=
  List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 _ (List.mem_zipIdx_iff_getElem?.mpr atK)

theorem edit_iff : (k,i) ∈ edits args ↔ args[k]? = some ⟨.RefMut,.reg i⟩ := by
  rw [edits,List.mem_filterMap]
  constructor
  · rintro ⟨⟨⟨mode,value⟩,n⟩,m,eq⟩
    cases mode <;> cases value <;> cases eq
    exact List.mem_zipIdx_iff_getElem?.mp m
  · exact fun atK => ⟨(⟨.RefMut,.reg i⟩,k),List.mem_zipIdx_iff_getElem?.mpr atK,rfl⟩

theorem edit_ok (ok : legal mutable params args dst = true) (mem : (k,i) ∈ edits args) :
    k < params.length ∧ mutable i = true ∧ params[k]? = some .RefMut ∧ dst ≠ some i := by
  have atK := edit_iff.mp mem
  have enabled := permitted ok atK
  simp only [permit,Bool.and_eq_true,decide_eq_true_eq] at enabled
  have atP : params[k]? = some .RefMut := by
    rw [← modes ok,List.getElem?_map,atK]; rfl
  exact ⟨(List.getElem?_eq_some_iff.mp atP).choose,enabled.1.1,atP,enabled.1.2⟩

theorem edit_exists (ok : legal mutable params args dst = true) (atP : params[k]? = some .RefMut) :
    ∃ i, (k,i) ∈ edits args := by
  rw [← modes ok,List.getElem?_map] at atP
  obtain ⟨⟨mode,value⟩,atK,eq⟩ := Option.map_eq_some_iff.mp atP
  change mode = .RefMut at eq
  subst mode
  have enabled := permitted ok atK
  cases value with
  | reg i => exact ⟨i,edit_iff.mpr atK⟩
  | _ => contradiction

theorem exclusive (ok : legal mutable params args dst = true)
    (mem : (k,i) ∈ edits args) (atJ : args[j]? = some a) (hit : a.value = .reg i) :
    j = k := by
  have enabled := permitted ok (edit_iff.mp mem)
  simp only [permit,Bool.and_eq_true] at enabled
  have apart := List.all_eq_true.mp enabled.2 (a,j) (List.mem_zipIdx_iff_getElem?.mpr atJ)
  exact (of_decide_eq_true apart).resolve_right (fun ne => ne hit)

theorem unique (ok : legal mutable params args dst = true)
    (left : (k,i) ∈ edits args) (right : (j,i) ∈ edits args) : j = k :=
  exclusive ok left (edit_iff.mp right) rfl

private theorem keep {es : List (Nat × Nat)} (safe : ∀ k, (k,i) ∉ es) :
    applyEdits out es s i = s i := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    have ne : i ≠ e.2 := fun eq => safe e.1 (by rw [eq]; exact List.mem_cons_self)
    exact (ih (s := fun m => if m = e.2 then out e.1 else s m)
      (fun k mem => safe k (List.mem_cons_of_mem _ mem))).trans (if_neg ne)

private theorem apply_one {es : List (Nat × Nat)} (mem : (k,i) ∈ es)
    (one : ∀ j, (j,i) ∈ es → j = k) : applyEdits out es s i = out k := by
  induction es generalizing s with
  | nil => contradiction
  | cons e es ih =>
    by_cases later : (k,i) ∈ es
    · exact ih (s := fun m => if m = e.2 then out e.1 else s m)
        later (fun j hit => one j (List.mem_cons_of_mem _ hit))
    have head := (List.mem_cons.mp mem).resolve_right later
    subst e
    have safe : ∀ j, (j,i) ∉ es := fun j hit => later
      ((one j (List.mem_cons_of_mem _ hit)) ▸ hit)
    exact (keep (s := fun m => if m = i then out k else s m) (out := out) safe).trans (if_pos rfl)

theorem restored (ok : legal mutable params args dst = true)
    (mem : (k,i) ∈ edits args) : restore args s out i = out k :=
  apply_one mem (fun _ hit => unique ok mem hit)

theorem preserved (safe : ∀ k, (k,i) ∉ edits args) : restore args s out i = s i :=
  keep safe

theorem result : resume args (some i) s out v i = some v := if_pos rfl

private theorem no_result (off : dst ≠ some i) : resume args dst s out v i = restore args s out i := by
  cases dst with
  | none => rfl
  | some j => exact if_neg (fun eq => off (congrArg some eq.symm))

theorem writeback_edit (ok : legal mutable params args dst = true)
    (mem : (k,i) ∈ edits args) : resume args dst s out v i = out k :=
  (no_result (edit_ok ok mem).2.2.2).trans (restored ok mem)

theorem unchanged_edit (off : dst ≠ some i) (safe : ∀ k, (k,i) ∉ edits args) :
    resume args dst s out v i = s i :=
  (no_result off).trans (preserved safe)

theorem writeback (ok : legal mutable params args dst = true)
    (atK : args[k]? = some ⟨.RefMut,.reg i⟩) : resume args dst s out v i = out k :=
  writeback_edit ok (edit_iff.mpr atK)

theorem unchanged (off : dst ≠ some i) (safe : ∀ k : Nat, args[k]? ≠ some ⟨.RefMut,.reg i⟩) :
    resume args dst s out v i = s i :=
  unchanged_edit off (fun k mem => safe k (edit_iff.mp mem))

end Makoto.S1.Owned
