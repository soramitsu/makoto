import FrameTransfer

/-! Root loans of the arithmetic fragment. The runtime records a
    parameter ordinal and a root slot only for mutable arguments. It
    discards the callee's non-parameter locals before following this
    sparse list and consumes the corresponding slots in order. -/

namespace NativeProof.Frames.Cursor
open CoreExec RuntimeFrame TypeErasure
set_option autoImplicit false
set_option maxHeartbeats 800000


abbrev Roots := List (Nat × Nat)

structure Binding where
  params : List Value
  slots : Slots
  roots : Roots

def record (i : Nat) (a : TArg) (tail : Roots) : Roots :=
  match a with
  | .mutable k => (i,k) :: tail
  | _ => tail

def entries (i : Nat) : List TArg → Roots
  | [] => []
  | a :: tail => record i a (entries (i+1) tail)

/-- Ordinary calls with executable parameters in declaration order.
    Projected places, ghost parameters and scratch storage are absent. -/
def bind (s : Slots) (i : Nat) : List TArg → Option Binding
  | [] => some ⟨[],s,[]⟩
  | a :: tail => do
    let value ← input s a
    let next := match a with
      | .mutable k => s.setIfInBounds k none
      | _ => s
    let rest ← bind next (i+1) tail
    return ⟨value :: rest.params,rest.slots,record i a rest.roots⟩

def truncate (s : Slots) (count : Nat) : Slots := (s.toList.take count).toArray

def writeRoots (finals caller : Slots) : Roots → Option Slots
  | [] => some caller
  | (i,k) :: tail => do
    let v ← read finals i
    let next ← put caller k v
    writeRoots (finals.setIfInBounds i none) next tail

variable {s : Slots} {i : Nat} {args : List TArg} {result : Binding}

theorem bound (ok : bind s i args = some result) :
    bindArgs s args = some result.params ∧ result.slots = suspended s args ∧
    result.roots = entries i args ∧ result.params.length = args.length := by
  induction args generalizing s i result with
  | nil =>
    cases Option.some.inj ok
    exact ⟨rfl,rfl,rfl,rfl⟩
  | cons a tail ih =>
    simp only [bind,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at ok
    obtain ⟨v,hd,rest,ran,rfl⟩ := ok
    change bind (transfer s a) (i+1) tail = some rest at ran
    obtain ⟨params,slots,roots,count⟩ := ih ran
    refine ⟨by simp [bindArgs,hd,params],slots,?_,?_⟩
    · exact congrArg (record i a) roots
    · exact congrArg Nat.succ count

theorem sparse (finals caller : Slots) (start : Nat) (argv : List TArg) :
    writeRoots finals caller (entries start argv) = restore finals start caller argv := by
  induction argv generalizing finals caller start with
  | nil => rfl
  | cons a tail ih =>
    cases a with
    | shared k | value op => exact ih _ _ _
    | mutable k => simp [entries,record,writeRoots,restore,ih]

theorem prefixRead (s : Slots) (i n : Nat) (inside : i < n) :
    read (truncate s n) i = read s i := by
  simp [truncate,RuntimeFrame.read,inside]

theorem prefixRestore (original caller : Slots) (argv : List TArg) :
    writeRoots (truncate original argv.length) caller (entries 0 argv) =
      restore original 0 caller argv := by
  rw [sparse]
  have cut : ∀ i, i < argv.length →
      read (truncate original argv.length) i = read original i :=
    fun i h => prefixRead original i _ h
  suffices agrees : ∀ (finals : Slots) (i : Nat) (args : List TArg) (s : Slots),
      i + args.length = argv.length →
      (∀ j, i ≤ j → j < argv.length → read finals j = read original j) →
      restore finals i s args = restore original i s args by
    exact agrees _ _ _ _ (Nat.zero_add _) (fun j _ h => cut j h)
  intro finals i args s len same
  clear cut
  induction args generalizing finals i s original with
  | nil => rfl
  | cons a tail ih =>
    simp only [List.length_cons] at len
    have left : i+1 + tail.length = argv.length := by omega
    cases a with
    | value o | shared n => exact ih _ _ _ _ left (fun j le => same j (by omega))
    | mutable k =>
      have current := same i (Nat.le_refl _) (by omega)
      cases val : read original i with
      | none => simp [restore,current,val]
      | some v =>
        cases putAt : put s k v with
        | none => simp [restore,current,val,putAt]
        | some next =>
          simp [restore,current,val,putAt]
          apply ih _ _ _ _ left
          intro j le hi
          have diff : i ≠ j := by omega
          simpa [RuntimeFrame.read,diff] using same j (by omega) hi

end NativeProof.Frames.Cursor
