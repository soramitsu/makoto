import FrameVectorAcquire

/-! Any permitted pass can be scheduled from the same state with
    the chosen allocator and no extra saved roots. Its concrete
    addresses may differ, while its storage projection is unique. -/

namespace NativeProof.Frames.Vector
open CoreExec RuntimeFrame RuntimeTrace RuntimeEntry TypeErasure
open Storage.Memory Storage.Memory.Events
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {p : Program} {h h' : Heap} {s t : File} {n : Nat}
    {k : List Cursor.Cursor} {l : Cursor.Link} {rest : List Storage.Memory.Frame}
    {saved : List Nat} {stmt : TStmt} {sig : Signal} {out : Storage.Memory.State} {x y : World}

private theorem canIssue (ok : Issue Raw.Events.primitive p h s ⟨stack rest,saved⟩ stmt h' t sig)
    (handled : handle h' n t k l rest sig = some out) (a : Allocator) :
    ∃ next u signal result, issue a p ⟨stack rest,[]⟩ h s stmt = some (next,u,signal) ∧
      handle next n u k l rest signal = some result := by
  cases ok with
  | copy made =>
    obtain ⟨⟨new,u⟩,done⟩ := canAssign made a ⟨stack rest,[]⟩
    exact ⟨new,u,.next,_,by simp [issue,write,done],rfl⟩
  | @computed e v d _ ran dst =>
    cases e with
    | use => cases ran
    | _ => exact ⟨h,s.setIfInBounds d (.val v),.next,_,by simp [issue,ran,store,dst],rfl⟩
  | assign made =>
    obtain ⟨⟨new,u⟩,done⟩ := canAssign made a ⟨stack rest,[]⟩
    exact ⟨new,u,.next,_,by simp [issue,write,done],rfl⟩
  | @bounds _ _ _ _ v d _ index len valid dst =>
    exact ⟨h,s.setIfInBounds d (.val v),.next,_,by simp [issue,index,len,valid,store,dst],rfl⟩
  | branch tested => exact ⟨_,_,_,_,by simp [issue,tested],handled⟩
  | loop => exact ⟨_,_,_,_,rfl,handled⟩
  | ret returned => exact ⟨_,_,_,_,by simp [issue,returned],handled⟩
  | @call d id args _ _ _ _ f target arity made size =>
    obtain ⟨_,_,_,plan⟩ := bindSlots made
    obtain ⟨b,computed⟩ := canBind (b := ⟨h,s,[],[]⟩) plan a ⟨stack rest,[]⟩
    have fits : b.args.length ≤ f.locals.length := by
      rw [length (bound computed),← length made]
      exact size
    have room : rest.length + 1 < maxDepth := by
      obtain ⟨_,space,_⟩ := Option.bind_eq_some_iff.mp handled
      simpa [guard] using space
    let child := Storage.Memory.enter f b.args (some ⟨d,b.writes⟩)
    refine ⟨b.heap,b.slots,.call child,.active n (rest ++ [⟨b.slots,k,l⟩,child]),?_,?_⟩
    · simp [issue,target,guard,arity,computed,fits,child]
    · simp [handle,guard,room]

theorem enabled (ran : Pass Raw.Events.primitive p x y) (a : Allocator) :
    ∃ z, next a p x = some z := by
  cases ran with
  | block => simp [next,Events.active,process]
  | instruction hit charged made handled =>
    have fit := (List.getElem?_eq_some_iff.mp hit).choose
    obtain ⟨_,_,_,_,done,result⟩ := canIssue made handled a
    simp [next,Events.active,process,Nat.ne_of_lt fit,hit,charged,done,result]
  | top charged entered => simp [next,Events.active,process,charged,entered]
  | again test entered => simp [next,Events.active,process,test,entered]
  | leave test => simp [next,Events.active,process,test]
  | body => simp [next,Events.active,process]

run_cmd do
  checkNativeProofAxioms ``enabled

end NativeProof.Frames.Vector
