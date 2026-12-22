import NestedLoanProgramLocals

/-! The projected program has three user-defined bodies. The five
bodyless intrinsics have no entry points in this closed call graph. -/
namespace Makoto.S1.Loans.Nested.Fixture.Bridge
open Regions.Core

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

abbrev Fn := Function (Option Frame) Value

def finish : Body := .ret (fun _ => .unit)

def helper (copy : Bool) (f : Routine) : Fn where
  pre := HelperPre copy
  body := emit f.plan.id f.helper finish
  total := true
  post s u v := ∃ a d b c t, s = some (args a d b c) ∧ u = some t ∧ v = .unit ∧
    run f.plan.id f.helper (args a d b c) = some t ∧ HelperResult copy a d t

def call (f : Routine) : Site :=
  site f.plan (Mixed.install f.plan.supplied) ⟨f.caller,3,"loan",1⟩

def CallerResult (ctx : Context) (f : Routine) (copy : Bool) (x y : Row) (t : Frame) :=
  SiteFacts copy x y ∧ ctx.valid t ∧ t 0 = some (output copy x y) ∧
  (∀ l ∈ f.plan.loans, ctx.argument l (frames copy x y).2) ∧
  (∀ l ∈ f.plan.loans, read t l = expected (frames copy x y).2 (returned copy x y) l) ∧
  (∀ gs, f.plan.loans.Perm gs → f.resume (input x y) gs = some t) ∧
  Preserved (call f) (frames copy x y).1 t

def fan (ctx : Context) (copy : Bool) (f : Routine) : Fn where
  pre s := ∃ x y, s = some (input x y)
  body := emit f.caller f.setup (.seq (call f).code finish)
  total := true
  post s u v := ∃ x y t, s = some (input x y) ∧ u = some t ∧ v = .unit ∧
    CallerResult ctx f copy x y t

def main : Fn where
  body := finish
  pre s := s = some (fun _ => none)
  post s u v := s = u ∧ v = .unit
  total := true

def absent : Fn where
  pre _ := False
  body := .abort ⟨0,0,"outside",1⟩
  post _ _ _ := False
  total := false

def program (ctx : Context) (copy : Bool) (f : Routine) : Environment where
  lookup
    | 5 => helper copy f
    | 6 => fan ctx copy f
    | 7 => main
    | _ => absent
  order := measureOrder Prod.fst

theorem wp_next {env : Environment} {caller : Caller} {op : Site} {s : Frame}
    {post : Post (Option Frame) Value} {tail : Body}
    (goals : Goals env caller op s (fun t => wp env caller tail post (some t))) :
    wp env caller (.seq op.code tail) post (some s) := by
  obtain ⟨entry,entered,pre,rank,returned⟩ := goals
  rw [wp]
  refine ⟨show (op.enter (some s)).isSome = true by rw [entered]; rfl,?_⟩
  rintro _ rfl
  change wp env caller (.seq (.call op.id op.enter op.resume) _) _ (some s)
  rw [wp,wp,entered]
  refine ⟨pre,rank,?_⟩
  intro out v h
  obtain ⟨t,done,good⟩ := returned out v h
  rw [done]
  refine ⟨rfl,?_⟩
  rintro _ rfl
  exact good

variable {ctx : Context} {row defn : Schema.StructDef} {copy : Bool} {s : Option Frame}

theorem helperGoals (env : Environment) (caller : Caller)
    (pre : (helper copy (code copy 2 2)).pre s) :
    wp env caller (helper copy (code copy 2 2)).body
      (returns (helper copy (code copy 2 2)) s) s := by
  obtain ⟨a,d,b,c,rfl,fa,fd,pre⟩ := pre
  obtain ⟨t,done,out⟩ := helperRun copy a d b c fa fd pre
  apply wp_emit done
  exact ⟨a,d,b,c,t,rfl,rfl,rfl,done,out⟩

theorem entering (copy : Bool) (x y : Row) :
    (call (code copy 2 2)).enter (some (frames copy x y).1) = some (frames copy x y).2 ∧
    HelperPre copy (some (frames copy x y).2) := by
  refine ⟨by cases copy <;> rfl,[x.a,x.b],[y.a,y.b],x.c,y.flag,by cases copy <;> rfl,
    ?_,?_,(inferred copy x y).call⟩ <;> change 2 ≤ 18446744073709551615 <;> decide

theorem posted {x y : Row} {out : Option Frame} {v : Value}
    (h : (helper copy (code copy 2 2)).post (some (frames copy x y).2) out v) :
    out = some (returned copy x y) ∧ v = .unit := by
  obtain ⟨a,d,b,c,t,start,rfl,rfl,done,_⟩ := h
  have executed := invoked copy x y
  rw [Option.some.inj start] at executed
  exact ⟨done.symm.trans executed,rfl⟩

theorem restoreCaller (decl : Declared ctx row defn) (copy : Bool) (x y : Row) :
    ∃ t, (call (code copy 2 2)).resume (some (frames copy x y).1)
        (some (returned copy x y)) .unit = some t ∧
      CallerResult ctx (code copy 2 2) copy x y t := by
  obtain ⟨typed,t,valid,result,reads,orders⟩ := decl.correct copy x y
  have same : (call (code copy 2 2)).resume (some (frames copy x y).1)
      (some (returned copy x y)) .unit =
      (code copy 2 2).resume (input x y) plan.loans := by cases copy <;> rfl
  have done := same.trans (orders _ (.refl _))
  exact ⟨t,done,inferred copy x y,valid,result,typed,reads,orders,resume_frame done⟩

theorem fanGoals (decl : Declared ctx row defn)
    (pre : (fan ctx copy (code copy 2 2)).pre s) :
    wp (program ctx copy (code copy 2 2)) (6,s)
      (fan ctx copy (code copy 2 2)).body (returns (fan ctx copy (code copy 2 2)) s) s := by
  obtain ⟨x,y,rfl⟩ := pre
  have setup : run 6 (code copy 2 2).setup (input x y) = some (frames copy x y).1 :=
    by cases copy <;> rfl
  apply wp_emit setup
  apply wp_next
  obtain ⟨entered,meets⟩ := entering copy x y
  refine ⟨_,entered,meets,fun _ => ⟨rfl,show 5 < 6 by decide⟩,?_⟩
  intro out v post
  obtain ⟨rfl,rfl⟩ := posted (copy := copy) (x := x) (y := y) post
  obtain ⟨t,done,all⟩ := restoreCaller decl copy x y
  exact ⟨t,done,x,y,t,rfl,rfl,rfl,all⟩

theorem allGoals (decl : Declared ctx row defn) (copy : Bool) :
    AllGoals (program ctx copy (code copy 2 2)) := by
  intro id s pre
  match id with
  | 5 => exact helperGoals (copy := copy) _ _ pre
  | 6 => exact fanGoals (copy := copy) decl pre
  | 7 => exact ⟨rfl,rfl⟩
  | 0 | 1 | 2 | 3 | 4 | _+8 => exact False.elim pre

theorem correct (decl : Declared ctx row defn) (copy : Bool) :
    Makoto.S1.Correct (program ctx copy (code copy 2 2)) :=
  Makoto.S1.sound (allGoals decl copy)

end Makoto.S1.Loans.Nested.Fixture.Bridge
