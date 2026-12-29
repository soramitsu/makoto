import FrameSlotOps

/-! A shared argument snapshots an existing live slot, a mutable
    argument transfers the whole slot with its storage tag intact.
    Returning from the call consumes only the recorded parameter slots. -/

namespace NativeProof.Frames.Storage
open CoreExec RuntimeFrame RuntimeTrace RuntimeEntry TypeErasure
set_option autoImplicit false
set_option maxHeartbeats 800000

def acquire (s : Locals) : TArg → Option (Live × Locals)
  | .value o => operand s o
  | .shared i => loan s i
  | .mutable i => take s i

structure Binding where
  params : List Live
  slots : Locals
  roots : Cursor.Roots

def Binding.project (b : Binding) : Cursor.Binding :=
  ⟨b.params.map Live.value,view b.slots,b.roots⟩

def bind (s : Locals) (i : Nat) : List TArg → Option Binding
  | [] => some ⟨[],s,[]⟩
  | a :: tail => do
    let (x,t) ← acquire s a
    let rest ← bind t (i+1) tail
    return ⟨x::rest.params,rest.slots,Cursor.record i a rest.roots⟩

def resize (n : Nat) (params : List Live) : Locals :=
  ((params.map Cell.live) ++ List.replicate (n-params.length) Cell.uninit).toArray

def cut (s : Locals) (count : Nat) : Locals := (s.toList.take count).toArray

def writeRoots (finals caller : Locals) : Cursor.Roots → Option Locals
  | [] => some caller
  | (i,k) :: tail => do
    let (v,rest) ← take finals i
    let next ← store caller k v
    writeRoots rest next tail

variable {s t : Locals} {i : Nat} {x : Live} {args : List TArg} {result : Binding}

theorem acquired {a : TArg} (ok : acquire s a = some (x,t)) :
    input (view s) a = some x.value ∧ view t = transfer (view s) a := by
  cases a with
  | value _ => exact copied ok
  | shared _ => exact loaned ok
  | mutable _ => exact taken ok

theorem bound (ok : bind s i args = some result) :
    Cursor.bind (view s) i args = some result.project := by
  induction args generalizing s i result with
  | nil => cases Option.some.inj ok; rfl
  | cons a tail ih =>
    simp only [bind,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at ok
    obtain ⟨⟨v,t⟩,head,rest,ran,rfl⟩ := ok
    obtain ⟨val,after⟩ := acquired head
    have suffix := ih ran
    rw [after] at suffix
    cases a <;> simp [transfer] at suffix <;> simp [Cursor.bind,val,suffix,Binding.project]

theorem resized (n : Nat) (params : List Live) :
    view (resize n params) = setup n (params.map Live.value) := by
  simp [view,resize,setup,Cell.value,Cell.executable,List.map_map,Function.comp_def]

theorem truncated (s : Locals) (n : Nat) :
    view (cut s n) = Cursor.truncate (view s) n := by
  simp [view,cut,Cursor.truncate,List.map_take]

theorem restored {finals : Locals} {roots : Cursor.Roots} (ok : writeRoots finals s roots = some t) :
    Cursor.writeRoots (view finals) (view s) roots = some (view t) := by
  induction roots generalizing finals s with
  | nil => cases ok; rfl
  | cons pair tail ih =>
    rcases pair with ⟨i,k⟩
    simp only [writeRoots,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨⟨v,remaining⟩,got,next,write,run⟩ := ok
    obtain ⟨val,after⟩ := taken got
    have rest := ih run
    rw [after] at rest
    simp [Cursor.writeRoots,val,stored write,rest]

end NativeProof.Frames.Storage
