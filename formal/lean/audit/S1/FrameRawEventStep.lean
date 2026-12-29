import FrameEventHistory
import FrameRawHistory

/-! The event loop may compute its primitive results with ordinary
    source values. It only needs the expressions of checked statements
    reached in a well-typed stack. Whole-slot transfers still carry
    their original addresses. -/

namespace NativeProof.Frames.Raw.Events
open CoreExec RuntimeFrame RuntimeTrace RuntimeEntry TypeErasure
open Storage.Memory Storage.Memory.Events
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

def primitive (h : Heap) (s : File) : TExpr → Option Value
  | .use _ => none
  | e => Raw.value (values h s) e

def Same (left right : Evaluator) : Prop :=
  ∀ h s ts (e : TExpr) t, Typed ts (values h s) → e.infer ts = some t → left h s e = right h s e

theorem compatible : Same primitive evaluate := by
  intro h s ts e t typed inf
  have agree := projection typed inf
  cases e with
  | use => rfl
  | _ => simpa only [primitive,evaluate] using agree.symm

variable {p : Program} {fs : Signatures} {f : TypedFn} {a : TStmt}
    {h h' : Heap} {s t : File} {r : Roots} {sig : Signal}
    {left right : Evaluator} {x y : World} {n : Nat}

theorem signal (same : Same left right) (typed : Typed f.locals (values h s))
    (valid : checkStmt f.locals f.signature fs a = true) (issued : Issue left p h s r a h' t sig) :
    Issue right p h s r a h' t sig := by
  cases issued with
  | copy made => exact .copy made
  | computed ran dst =>
    simp only [checkStmt,Bool.and_eq_true] at valid
    obtain ⟨_,_,inf⟩ := Raw.same valid.2
    rw [same _ _ _ _ _ typed inf] at ran
    exact .computed ran dst
  | assign made => exact .assign made
  | bounds index len good dst => exact .bounds index len good dst
  | branch test => exact .branch test
  | loop => exact .loop
  | call target arity made size => exact .call target arity made size
  | ret result => exact .ret result

def ReadyAt (fs : Signatures) (x : World) : Prop := Safe fs (flip x).read.project

theorem convert (same : Same left right) (safe : ReadyAt fs x) (go : Pass left p x y) :
    Pass right p x y := by
  cases go with
  | block => exact .block
  | instruction hit charged issued handled =>
    simp only [ReadyAt,current,List.reverse_append,List.reverse_singleton,List.singleton_append,
      Storage.Memory.active,World.read,Storage.Memory.State.read,List.map_cons,
      Frame.read,Storage.Machine.project,Storage.Activation.project,valuesRead,Safe] at safe
    obtain ⟨_,_,typed,ready,_⟩ := safe
    exact .instruction hit charged (signal same typed (nextStmt ready hit).1 issued) handled
  | top charged entered => exact .top charged entered
  | again test entered => exact .again test entered
  | leave test => exact .leave test
  | body => exact .body

theorem pass (safe : ReadyAt fs x) :
    Pass primitive p x y ↔ Pass evaluate p x y :=
  ⟨convert compatible safe,convert (fun h s ts e t typed inf =>
    (compatible h s ts e t typed inf).symm) safe⟩

theorem after (checked : Checked p fs) (safe : ReadyAt fs x)
    (go : Pass evaluate p x y) : ReadyAt fs y :=
  preserved checked safe (Storage.advance (Storage.Memory.advance (forward go)))

theorem paths (checked : Checked p fs) (safe : ReadyAt fs x) :
    Path primitive p n x y ↔ Path evaluate p n x y := by
  constructor
  · intro ran
    induction ran with
    | stop => exact .stop
    | step edge _ ih =>
      have go := (pass safe).mp edge
      exact .step go (ih (after checked safe go))
  · intro ran
    induction ran with
    | stop => exact .stop
    | step edge _ ih => exact .step ((pass safe).mpr edge) (ih (after checked safe edge))

run_cmd do
  checkNativeProofAxioms ``compatible
  checkNativeProofAxioms ``signal
  checkNativeProofAxioms ``convert
  checkNativeProofAxioms ``paths

end NativeProof.Frames.Raw.Events
