import FrameSlotDriver

/-! Projecting each suspended and active slot commutes with every
    successful operation of the storage-aware driver. -/

namespace NativeProof.Frames.Storage
open CoreExec RuntimeFrame RuntimeTrace RuntimeEntry TypeErasure
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {p : Program} {n : Nat} {s : Locals} {k : List Cursor.Cursor}
    {l : Cursor.Link} {rest : List Activation} {a : TStmt} {x y : Machine}

theorem dispatch (ran : statement p n s k l rest a = some y) :
    Cursor.statement p n (view s) k l (rest.map Activation.project) a = some y.project := by
  cases a with
  | letv d e =>
    simp only [statement,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at ran
    obtain ⟨⟨v,source⟩,eval,t,write,rfl⟩ := ran
    obtain ⟨r,val,result,same⟩ := evaluated eval
    have after := stored write
    rw [same] at after
    simp [Cursor.statement,val,result,after,Machine.project,Activation.project]
  | assign pl o =>
    simp only [statement,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at ran
    obtain ⟨t,wrote,rfl⟩ := ran
    obtain ⟨v,read,write⟩ := assigned wrote
    simp [Cursor.statement,read,write,Machine.project,Activation.project]
  | bounds d o pl =>
    simp only [statement,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at ran
    obtain ⟨i,idx,size,len,t,dest,rfl⟩ := ran
    simp [Cursor.statement,idx,len,bounded dest,Machine.project,Activation.project]
  | branch o yes no =>
    simp only [statement,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at ran
    obtain ⟨b,test,rfl⟩ := ran
    simp [Cursor.statement,test,Machine.project,Activation.project]
  | loop h o b =>
    cases ran
    rfl
  | call d id args =>
    simp only [statement,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at ran
    obtain ⟨f,target,_,count,built,binding,_,fit,_,room,rfl⟩ := ran
    simp [guard] at count fit room
    simp [Cursor.statement,target,count,guard,bound binding,Binding.project,fit,room,
      Machine.project,freshFrame]
    rfl
  | ret o =>
    simp only [statement,Option.bind_eq_bind,Option.bind_eq_some_iff] at ran
    obtain ⟨v,val,fin⟩ := ran
    simp [Cursor.statement,val,finished fin]

theorem advance (ran : next p x = some y) : Cursor.next p x.project = some y.project := by
  cases x with
  | returned => cases ran
  | active n frames =>
    cases frames with
    | nil => cases ran
    | cons top rest =>
      rcases top with ⟨s,k,l⟩
      cases k with
      | nil => cases ran
      | cons c k =>
        simp only [Machine.project.eq_1,List.map_cons,Activation.project]
        cases c with
        | block stmts pc =>
          by_cases endAt : pc = stmts.length
          · simp [next,endAt] at ran
            subst y
            simp [Cursor.next,endAt,Machine.project,Activation.project]
          simp only [next,if_neg endAt,Option.bind_eq_bind,Option.bind_eq_some_iff] at ran
          obtain ⟨_,_,a,found,m,paid,exec⟩ := ran
          simp [Cursor.next,endAt,found,paid,dispatch exec]
        | loop h o b phase =>
          cases phase with
          | top =>
            simp only [next,Option.bind_eq_bind,Option.bind_eq_some_iff,
              Option.pure_def,Option.some.injEq] at ran
            obtain ⟨m,paid,rfl⟩ := ran
            simp [Cursor.next,paid,Machine.project,Activation.project]
          | head =>
            simp only [next,Option.bind_eq_bind,Option.bind_eq_some_iff] at ran
            obtain ⟨test,value,ran⟩ := ran
            cases test <;> simp at ran <;> subst y <;>
              simp [Cursor.next,value,Machine.project,Activation.project]
          | body =>
            cases ran
            rfl

end NativeProof.Frames.Storage
