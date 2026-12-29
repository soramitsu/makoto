import FrameSlotReflection

/-! Every suspension and sparse restoration possible on ordinary
    values is also possible with ownership tags. This includes repeated
    parameter ordinals, inaccessible roots and failing destinations. -/

namespace NativeProof.Frames.Storage
open CoreExec RuntimeFrame RuntimeTrace RuntimeEntry TypeErasure
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

theorem bindView (s : Locals) (i : Nat) (args : List TArg) :
    (bind s i args).map Binding.project = Cursor.bind (view s) i args := by
  induction args generalizing s i with
  | nil => rfl
  | cons a tail ih =>
    cases call : acquire s a with
    | none =>
      have fail : input (view s) a = none := by rw [← argumentView,call]; rfl
      simp [Cursor.bind,bind,call,fail]
    | some acquiredPair =>
      rcases acquiredPair with ⟨x,t⟩
      obtain ⟨got,slots⟩ := acquired call
      have rest := ih t (i+1)
      rw [slots] at rest
      cases a <;> simp [transfer] at rest <;>
        simp only [Cursor.bind,bind,call,got,← rest,Option.bind_eq_bind,Option.pure_def,
          Option.bind_some] <;>
        cases bind t (i+1) tail <;> rfl

theorem rootsView (finals s : Locals) (roots : Cursor.Roots) :
    (writeRoots finals s roots).map view = Cursor.writeRoots (view finals) (view s) roots := by
  induction roots generalizing finals s with
  | nil => rfl
  | cons pair tail ih =>
    rcases pair with ⟨i,k⟩
    cases got : take finals i with
    | none =>
      have fail : read (view finals) i = none := by rw [← takeView,got]; rfl
      simp [Cursor.writeRoots,writeRoots,got,fail]
    | some popped =>
      rcases popped with ⟨x,rest⟩
      obtain ⟨val,same⟩ := taken got
      cases saved : store s k x with
      | none =>
        have fail : put (view s) k x.value = none := by rw [← storeView,saved]; rfl
        simp [Cursor.writeRoots,writeRoots,got,val,saved,fail]
      | some dest =>
        have suffix := ih rest dest
        rw [same] at suffix
        simp [Cursor.writeRoots,writeRoots,got,val,saved,stored saved,suffix]

theorem finishView (n : Nat) (s : Locals) (l : Cursor.Link) (rest : List Activation) (v : Value) :
    (finish n s l rest v).map Machine.project =
      Cursor.finish n (view s) l (rest.map Activation.project) v := by
  rcases l with ⟨count,pending⟩
  cases pending with
  | none => simp [finish,Cursor.finish,Machine.project,truncated]
  | some record =>
    cases rest with
    | nil => rfl
    | cons parent rest =>
      cases restored : writeRoots (cut s count) parent.slots record.writeback with
      | none =>
        simp [finish,Cursor.finish,Activation.project,← truncated,← rootsView,restored]
      | some post =>
        have saved := storeView post record.dst ⟨.val,v⟩
        change _ = put (view post) record.dst v at saved
        simp only [finish,Cursor.finish,Activation.project,← truncated,← rootsView,restored,
          List.map_cons,Option.map_some,Option.bind_eq_bind,Option.bind_some,← saved]
        cases store post record.dst ⟨.val,v⟩ <;> rfl

end NativeProof.Frames.Storage
