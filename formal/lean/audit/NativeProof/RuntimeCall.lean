import audit.NativeProof.RuntimeFrame

/-! Copy-in, size extension and restoration for the kernel's unprojected
value, shared and mutable arguments. Successful restoration supplies every
mutable value; an uninitialized return slot is rejected by production. -/
namespace NativeProof.RuntimeFrame
open TypeErasure CoreExec

def input (s : Slots) : TArg → Option Value
  | .value o => o.typed (read s)
  | .shared k | .mutable k => read s k

theorem input_erases (s : Slots) (a : TArg) :
    (input s a).map Value.erase = arg (erase s) a.erase := by
  cases a with
  | value o => exact operand_commutes _ _ (slot_relation s) o
  | shared k | mutable k => exact slot_relation s k

theorem inputs_erased (s : Slots) (args : List TArg) (vs : List Value)
    (readAll : args.mapM (input s) = some vs) :
    (args.map TArg.erase).mapM (arg (erase s)) = some (vs.map Value.erase) := by
  induction args generalizing vs with
  | nil =>
    cases Option.some.inj readAll
    rfl
  | cons hd tl ih =>
    cases a : input s hd with
    | none => simp [List.mapM_cons, a] at readAll
    | some v =>
      cases b : tl.mapM (input s) with
      | none => simp [List.mapM_cons, a, b] at readAll
      | some ws =>
        simp [List.mapM_cons, a, b] at readAll
        subst vs
        have first := (input_erases s hd).symm
        rw [a] at first
        simp [List.mapM_cons, first, ih ws b]

/-- Under the validated parameter-count precondition, resize extends the
initial parameter vector with precisely the missing uninitialized slots. -/
def setup (n : Nat) (params : List Value) : Slots :=
  ((params.map some) ++ List.replicate (n-params.length) none).toArray

theorem setup_erases (fn : Fn) (params : List Value) (fit : params.length ≤ fn.count) :
    bind fn (params.map Value.erase) = some (erase (setup fn.count params)) := by
  simp [CoreExec.bind, guard, fit, setup, erase, eraseSlot, List.map_map, Function.comp_def]

/-- Parameter-prefix truncation on return. Only indices already recorded
during copy-in are consulted by the caller's write-back loop. -/
def finalParam (callee : Slots) (count i : Nat) : Option Value := do
  let slot ← (callee.toList.take count)[i]?
  slot

theorem finalParam_read (callee : Slots) (count i : Nat) (inside : i < count) :
    finalParam callee count i = read callee i := by
  simp [finalParam, read, inside]
  rfl

def copyOut (callee : Slots) (count : Nat) : Nat → Slots → List TArg → Option Slots
  | _, caller, [] => some caller
  | i, caller, a :: rest => do
    let next ← match a with
      | .mutable k => do put caller k (← finalParam callee count i)
      | _ => some caller
    copyOut callee count (i+1) next rest

private def copyOne (callee : Frame) (fr : Frame) (a : Arg × Nat) : Option Frame := do
  match a.1 with
  | .mutable k => setLocal fr k (← callee[a.2]?)
  | _ => return fr

private theorem initialized (s : Slots) (i : Nat) (v : Value) (val : read s i = some v) :
    (erase s)[i]? = some v.erase := by
  unfold read at val
  cases h : s[i]? with
  | none => simp [h] at val
  | some x =>
    cases x with
    | none => simp [h] at val
    | some w =>
      simp [h] at val
      subst w
      simp [erase,h,eraseSlot]

private theorem copied (callee : Slots) (count : Nat) (args : List TArg) (i : Nat)
    (caller next : Slots) (fit : i+args.length ≤ count)
    (success : copyOut callee count i caller args = some next) :
    ((args.map TArg.erase).zipIdx i).foldlM (copyOne (erase callee)) (erase caller) = some (erase next) := by
  induction args generalizing i caller with
  | nil =>
    cases Option.some.inj success
    rfl
  | cons a args ih =>
    have index : i < count := by simp at fit; omega
    have rest : i+1+args.length ≤ count := by simp at fit; omega
    simp only [List.map_cons,List.zipIdx_cons,List.foldlM_cons]
    cases a with
    | value o | shared o =>
      exact ih (i+1) caller rest success
    | mutable k =>
      cases hv : finalParam callee count i with
      | none => simp [copyOut,hv] at success
      | some v =>
        cases hw : put caller k v with
        | none => simp [copyOut,hv,hw] at success
        | some post =>
          have ci := initialized callee i v ((finalParam_read callee count i index) ▸ hv)
          have localSame := (put_erases caller k v).symm
          rw [hw] at localSame
          simp [copyOut,hv,hw] at success
          change (copyOne (erase callee) (erase caller) (.mutable k, i) >>= _) = _
          simp [copyOne, ci, localSame, ih (i+1) post rest success]

theorem copyOut_erases (callee caller next : Slots) (args : List TArg)
    (success : copyOut callee args.length 0 caller args = some next) :
    restore (erase caller) (erase callee) (args.map TArg.erase) = some (erase next) :=
  copied callee args.length args 0 caller next (by simp) success

/-- A successful nested call resumes the exact original caller continuation
after restoring all mutable arguments in source order, then storing the
result. Thus an eventual alias between destinations is updated in order. -/
theorem call_step (program : Nat → Option Fn) (fuel id dst : Nat) (args : List TArg) (body : Fn)
    (caller callee restored next : Slots) (params : List Value) (ret : Value) (tail : List Stmt)
    (lookup : program id = some body) (arguments : args.mapM (input caller) = some params)
    (fit : params.length ≤ body.count)
    (returns : run program fuel (erase (setup body.count params)) body.body = some (ret.erase, erase callee))
    (mutation : copyOut callee args.length 0 caller args = some restored)
    (result : put restored dst ret = some next) :
    run program (fuel+1) (erase caller) (.call dst id (args.map TArg.erase) :: tail) =
      run program fuel (erase next) tail := by
  have write := (put_erases restored dst ret).symm
  rw [result] at write
  simp [run, lookup, inputs_erased caller args params arguments, setup_erases body params fit,
    returns, copyOut_erases callee caller restored args mutation, write]

end NativeProof.RuntimeFrame
