import FrameCharge

/-! Local simulation, including a single host iteration that both retires
    a callee and resumes its caller. No assumption about the depth of a
    linked stack, the contents of its slots or the block counter. -/

namespace NativeProof.Frames.Cursor
open CoreExec RuntimeFrame RuntimeTrace RuntimeEntry TypeErasure
set_option autoImplicit false
set_option maxHeartbeats 800000


variable {s : Slots} {o : TOp}

theorem tested {b : Bool} (ok : flag s o = some b) :
    o.typed (read s) = some (.flag b) := by
  cases val : o.typed (read s) with
  | none => simp [flag,val] at ok
  | some v => cases v <;> simp [flag,val] at ok <;> rw [ok]

theorem indexed {i : Nat} (ok : index s o = some i) :
    ∃ tag, o.typed (read s) = some (.number tag i) := by
  cases val : o.typed (read s) with
  | none => simp [index,val] at ok
  | some v => cases v <;> simp [index,val] at ok <;> exact ⟨_,by rw [ok]⟩

theorem sized {size : Nat} {place : Place} (ok : length s place = some size) :
    ∃ ns, atPlace s place = some (.words ns) ∧ size = ns.length := by
  cases val : atPlace s place with
  | none => simp [length,val] at ok
  | some v => cases v <;> simp [length,val] at ok <;> exact ⟨_,rfl,ok.symm⟩

variable {p : Program} {n m : Nat} {l : Link} {rest : List Activation}
    {stack : List Caller} {k : List Cursor} {x : State} {y : Machine}

def follows (p : Program) (x : State) (y : Machine) : Prop :=
  ∃ z, Matches y z ∧ Strict p x z

theorem returns {v : Value} (linked : Links l rest stack)
    (ret : Step p maxSteps maxDepth x (.done m stack s v))
    (ran : finish m s l rest v = some y) : follows p x y := by
  cases linked with
  | base =>
    simp [finish] at ran
    subst y
    exact ⟨_,.done,.one ret⟩
  | push parent =>
    simp only [finish,prefixRestore,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at ran
    obtain ⟨post,restored,t,written,rfl⟩ := ran
    exact ⟨_,.live parent,.pop ret (.resume restored written)⟩

theorem dispatch {a : TStmt} {tail : List TStmt} {code : List Cont}
    (paid : RuntimeEntry.step n maxSteps = some m)
    (linked : Links l rest stack) (pc : k.map project = .block tail :: code)
    (ran : statement p m s k l rest a = some y) :
    follows p (.live n stack s (.block (a::tail) :: code)) y := by
  cases a with
  | letv d e =>
    simp only [statement,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at ran
    obtain ⟨v,value,t,dest,rfl⟩ := ran
    refine ⟨_,.live linked,.one ?_⟩
    rw [pc]
    exact .update paid (.letv value dest)
  | assign place o =>
    simp only [statement,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at ran
    obtain ⟨v,value,t,dest,rfl⟩ := ran
    refine ⟨_,.live linked,.one ?_⟩
    rw [pc]
    exact .update paid (.assign value dest)
  | bounds d o place =>
    simp only [statement,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at ran
    obtain ⟨i,idx,size,len,t,dest,rfl⟩ := ran
    obtain ⟨tag,val⟩ := indexed idx
    obtain ⟨ns,array,rfl⟩ := sized len
    refine ⟨_,.live linked,.one ?_⟩
    rw [pc]
    exact .update paid (.bounds val array dest)
  | branch o yes no =>
    simp only [statement,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at ran
    obtain ⟨b,value,rfl⟩ := ran
    refine ⟨_,.live linked,.one ?_⟩
    simp only [List.map_cons,project,List.drop_zero,pc]
    exact .branch paid (tested value)
  | loop h o b =>
    simp [statement] at ran
    subst y
    refine ⟨_,.live linked,.one ?_⟩
    simp only [List.map_cons,project,pc]
    exact .loop paid
  | ret o =>
    simp only [statement,Option.bind_eq_bind,Option.bind_eq_some_iff] at ran
    obtain ⟨v,value,fin⟩ := ran
    exact returns linked (.ret paid value) fin
  | call d id args =>
    simp only [statement,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at ran
    obtain ⟨f,target,_,_,built,binding,_,fit,_,room,rfl⟩ := ran
    simp [guard] at fit room
    obtain ⟨inputs,retained,roots,count⟩ := bound binding
    unfold fresh
    rw [roots,count,retained]
    refine ⟨_,.live (.push linked),.one ?_⟩
    rw [pc]
    apply Step.call paid target inputs fit
    simp [RuntimeEntry.enter]
    rw [← depth linked]
    omega

theorem advance {machine : Machine} (before : Matches machine x)
    (ran : next p machine = some y) : follows p x y := by
  cases before with
  | done => cases ran
  | @live n s k l rest stack linked =>
    cases k with
    | nil => cases ran
    | cons c k =>
      simp only [List.map_cons]
      cases c with
      | block stmts pc =>
        by_cases endAt : pc = stmts.length
        · simp [next,endAt] at ran
          subst y
          simp only [project,endAt,List.drop_length]
          exact ⟨_,.live linked,.one .pop⟩
        simp only [next,if_neg endAt,Option.bind_eq_bind,Option.bind_eq_some_iff] at ran
        obtain ⟨_,_,a,found,m,paid,ran⟩ := ran
        simp only [project,suffix found]
        exact dispatch paid linked rfl ran
      | loop h o b phase =>
        cases phase with
        | top =>
          simp only [next,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at ran
          obtain ⟨m,paid,rfl⟩ := ran
          exact ⟨_,.live linked,.one (.top paid)⟩
        | head =>
          simp only [next,Option.bind_eq_bind,Option.bind_eq_some_iff] at ran
          obtain ⟨test,value,ran⟩ := ran
          cases test <;> simp at ran <;> subst y
          · exact ⟨_,.live linked,.one (.stop (tested value))⟩
          · exact ⟨_,.live linked,.one (.again (tested value))⟩
        | body =>
          simp [next] at ran
          subst y
          exact ⟨_,.live linked,.one .body⟩

end NativeProof.Frames.Cursor
