import audit.NativeProof.RuntimeCall

/-! Unprojected kernel arguments in source order. The callee receives
    the current contents of a mutable slot and the caller is suspended
    with that slot empty. Return transfers the final parameter, leaving
    an empty slot behind in the retiring frame. -/
namespace NativeProof.Frames
open RuntimeFrame TypeErasure
set_option autoImplicit false
set_option maxHeartbeats 800000

def transfer (s : Slots) : TArg → Slots
  | .mutable i => s.setIfInBounds i none
  | _ => s

def suspended (s : Slots) (args : List TArg) : Slots :=
  args.foldl transfer s

def bindArgs (s : Slots) : List TArg → Option (List Value)
  | [] => some []
  | a::rest => do
    let v ← input s a
    let tail ← bindArgs (transfer s a) rest
    return v :: tail

def restore (finals : Slots) (i : Nat) (caller : Slots) : List TArg → Option Slots
  | [] => some caller
  | .mutable k :: rest => do
    let v ← read finals i
    let next ← put caller k v
    restore (finals.setIfInBounds i none) (i+1) next rest
  | _ :: rest => restore finals (i+1) caller rest

variable {s t : Slots} {args : List TArg} {vals : List Value} {a : TArg} {v : Value}

/-- Any value still available after earlier arguments was also
    available in the initial caller. No alias hypothesis is needed. -/
def Sub (s t : Slots) := ∀ i v, read s i = some v → read t i = some v

theorem restrict (rel : Sub s t) (a : TArg) : Sub (transfer s a) t := by
  intro j v found
  apply rel
  cases a with
  | mutable i =>
    by_cases eq : i = j
    · subst j
      simp [transfer,RuntimeFrame.read,Array.getElem?_setIfInBounds] at found
      split at found <;> cases found
    · simpa [transfer,RuntimeFrame.read,eq] using found
  | _ => exact found

theorem available (rel : Sub s t) (ok : input s a = some v) : input t a = some v := by
  cases a with
  | shared i | mutable i => exact rel i _ ok
  | value o =>
    cases o with
    | copy i => exact rel i _ ok
    | _ => exact ok

theorem bindFrom (rel : Sub s t) (ok : bindArgs s args = some vals) :
    args.mapM (input t) = some vals := by
  induction args generalizing s vals with
  | nil => simpa [bindArgs] using ok
  | cons a rest ih =>
    simp only [bindArgs,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at ok
    obtain ⟨v,hd,vs,tail,rfl⟩ := ok
    simp [List.mapM_cons,available rel hd,ih (restrict rel a) tail]

theorem inputs (ok : bindArgs s args = some vals) : args.mapM (input s) = some vals :=
  bindFrom (fun _ _ h => h) ok

/-- Suspended callers can differ only at pending mutable destinations. -/
def Pending (args : List TArg) (s t : Slots) :=
  s.size = t.size ∧ ∀ i, TArg.mutable i ∉ args → s[i]? = t[i]?

theorem pending (s : Slots) (args : List TArg) : Pending args (suspended s args) s := by
  induction args generalizing s with
  | nil => exact ⟨rfl,fun _ _ => rfl⟩
  | cons a rest ih =>
    obtain ⟨size,same⟩ := ih (transfer s a)
    change Pending (a::rest) (suspended (transfer s a) rest) s
    refine ⟨size.trans ?_,?_⟩
    · cases a <;> simp [transfer]
    intro i free
    have split := not_or.mp (mt List.mem_cons.mpr free)
    rw [same i split.2]
    cases a with
    | mutable j =>
      have diff : j ≠ i := fun h => split.1 (congrArg TArg.mutable h.symm)
      exact Array.getElem?_setIfInBounds_ne diff
    | _ => rfl

theorem restored (finals : Slots) (count i : Nat) (agree : Pending args s t) :
    copyOut finals count i s args = copyOut finals count i t args := by
  induction args generalizing i s t with
  | nil =>
    have equal : s = t := Array.ext_getElem? (fun j => agree.2 j (by simp))
    rw [equal]
  | cons a rest ih =>
    cases a with
    | value o | shared n =>
      exact ih _ ⟨agree.1,fun j free => agree.2 j (by simp [free])⟩
    | mutable n =>
      cases val : finalParam finals count i with
      | none => simp [copyOut,val]
      | some v =>
        by_cases ok : n < s.size
        · have ok' : n < t.size := agree.1 ▸ ok
          simp [copyOut,val,put,ok,ok']
          apply ih
          refine ⟨by simp [agree.1],?_⟩
          intro j free
          by_cases eq : n = j
          · subst j
            simp [ok,ok']
          · rw [Array.getElem?_setIfInBounds_ne eq,Array.getElem?_setIfInBounds_ne eq]
            exact agree.2 j (by simp [free,Ne.symm eq])
        · have no : ¬n < t.size := agree.1 ▸ ok
          simp [copyOut,val,put,ok,no]

theorem retire (finals original : Slots) (count i : Nat) (tail : i + args.length = count)
    (same : ∀ j, i ≤ j → read finals j = read original j) :
    restore finals i s args = copyOut original count i s args := by
  induction args generalizing finals i s with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.length_cons] at tail
    have size : i+1 + rest.length = count := by omega
    cases a with
    | value o | shared n => exact ih _ _ size (fun j le => same j (by omega))
    | mutable n =>
      have live := finalParam_read original count i (by omega)
      cases val : read original i with
      | none => simp [restore,copyOut,live,same i (Nat.le_refl _),val]
      | some v =>
        cases dest : put s n v with
        | none => simp [restore,copyOut,live,same i (Nat.le_refl _),val,dest]
        | some next =>
          simp [restore,copyOut,live,same i (Nat.le_refl _),val,dest]
          apply ih _ _ size
          intro j le
          have diff : i ≠ j := by omega
          simpa [RuntimeFrame.read,diff] using same j (by omega)

theorem writeback (finals s : Slots) (args : List TArg) :
    restore finals 0 (suspended s args) args = copyOut finals args.length 0 s args := by
  rw [retire finals finals args.length _ (Nat.zero_add _) (fun _ _ => rfl)]
  exact restored _ _ _ (pending s args)

end NativeProof.Frames
