import FrameRawStack

/-! Preservation for the dispatcher and for every cursor movement.
    Fallthrough, resumed calls and both exits of a loop head are included. -/

namespace NativeProof.Frames.Raw
open CoreExec RuntimeFrame RuntimeTrace RuntimeEntry TypeErasure
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {fs : Signatures} {p : Program} {f : TypedFn} {s : Slots} {k : List Cursor.Cursor}
    {l : Cursor.Link} {rest : List Cursor.Activation} {n : Nat}
    {x y : Cursor.Machine} {a : TStmt}

theorem nextStmt {stmts : List TStmt} {pc : Nat}
    (ready : Ready fs f (.block stmts pc :: k)) (got : stmts[pc]? = some a) :
    checkStmt f.locals f.signature fs a = true ∧ Ready fs f (.block stmts (pc+1) :: k) := by
  obtain ⟨valid,more⟩ := ready
  rw [Cursor.suffix got,checkBlock,Bool.and_eq_true] at valid
  exact ⟨valid.1,valid.2,more⟩

theorem same {u v : Option Ty} (ok : matchesType u v = true) :
    ∃ t, u = some t ∧ v = some t := by
  cases u <;> simp [matchesType] at ok
  exact ⟨_,rfl,ok.symm⟩

private theorem indexFits {i : Nat} {o : TOp} (typed : Typed f.locals s)
    (decl : o.infer f.locals = some .size) (got : Cursor.index s o = some i) : i < 2^64 := by
  cases h : o.typed (read s) with
  | none => simp [Cursor.index,h] at got
  | some v =>
    have fits := picked typed decl h
    cases v with
    | flag | words => contradiction
    | number tag n =>
      simp [Cursor.index,h] at got
      subst i
      simpa [Fits,wordType] using fits.2

theorem dispatch (checked : Checked p fs)
    (valid : f.valid fs = true) (typed : Typed f.locals s) (ready : Ready fs f k)
    (link : Chain fs f l rest) (decl : checkStmt f.locals f.signature fs a = true)
    (hit : Cursor.statement p n s k l rest a = some y) : Safe fs y := by
  cases a with
  | call => exact called checked valid typed ready link decl hit
  | ret o =>
    simp [checkStmt] at decl
    simp only [Cursor.statement,Option.bind_eq_bind,Option.bind_eq_some_iff] at hit
    obtain ⟨v,read,done⟩ := hit
    exact resumed valid typed link (picked typed decl read) done
  | letv d e =>
    simp only [checkStmt,Bool.and_eq_true] at decl
    obtain ⟨t,dest,inf⟩ := same decl.2
    simp only [Cursor.statement,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at hit
    obtain ⟨v,_,out,set,rfl⟩ := hit
    exact ⟨f,valid,written typed dest (evalFits typed inf v.property) set,ready,link⟩
  | assign pl o =>
    simp only [checkStmt,Bool.and_eq_true] at decl
    obtain ⟨t,dest,inf⟩ := same decl.2
    simp only [Cursor.statement,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at hit
    obtain ⟨v,read,out,set,rfl⟩ := hit
    exact ⟨f,valid,assign_typed _ _ _ _ _ _ typed dest (picked typed inf read) set,ready,link⟩
  | bounds d o pl =>
    simp [checkStmt] at decl
    obtain ⟨⟨⟨_,dest⟩,inf⟩,_⟩ := decl
    simp only [Cursor.statement,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at hit
    obtain ⟨i,get,size,_,out,set,rfl⟩ := hit
    exact ⟨f,valid,bounds_typed _ _ _ _ _ _ typed dest (indexFits typed inf get) set,ready,link⟩
  | branch o yes no =>
    simp only [checkStmt,Bool.and_eq_true] at decl
    simp only [Cursor.statement,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at hit
    obtain ⟨test,_,rfl⟩ := hit
    refine ⟨f,valid,typed,⟨?_,ready⟩,link⟩
    cases test
    · exact decl.2
    · exact decl.1.2
  | loop h o b =>
    simp only [checkStmt,Bool.and_eq_true] at decl
    cases Option.some.inj hit
    exact ⟨f,valid,typed,⟨decl.1.1,decl.2,ready⟩,link⟩

theorem preserved (checked : Checked p fs) (safe : Safe fs x)
    (hit : Cursor.next p x = some y) : Safe fs y := by
  cases x with
  | returned => cases hit
  | active n frames =>
    cases frames with
    | nil => cases hit
    | cons top rest =>
      rcases top with ⟨s,k,l⟩
      obtain ⟨f,valid,typed,ready,link⟩ := safe
      cases k with
      | nil => cases hit
      | cons c k =>
        cases c with
        | block stmts pc =>
          by_cases atEnd : pc = stmts.length
          · simp [Cursor.next,atEnd] at hit
            subst y
            exact ⟨f,valid,typed,ready.2,link⟩
          simp only [Cursor.next,if_neg atEnd,Option.bind_eq_bind,Option.bind_eq_some_iff] at hit
          obtain ⟨_,_,a,get,m,_,ran⟩ := hit
          obtain ⟨decl,after⟩ := nextStmt ready get
          exact dispatch checked valid typed after link decl ran
        | loop h o b phase =>
          obtain ⟨head,body,after⟩ := ready
          cases phase with
          | top =>
            simp only [Cursor.next,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
              Option.some.injEq] at hit
            obtain ⟨_,_,rfl⟩ := hit
            exact ⟨f,valid,typed,⟨head,head,body,after⟩,link⟩
          | head =>
            cases test : Cursor.flag s o with
            | none => simp [Cursor.next,test] at hit
            | some v =>
              cases v <;> simp [Cursor.next,test] at hit <;> subst y
              · exact ⟨f,valid,typed,after,link⟩
              · exact ⟨f,valid,typed,⟨body,head,body,after⟩,link⟩
          | body =>
            cases Option.some.inj hit
            exact ⟨f,valid,typed,⟨head,body,after⟩,link⟩

end NativeProof.Frames.Raw
