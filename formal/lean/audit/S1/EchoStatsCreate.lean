import EchoStatsUpdate
import EchoStatsRows
import StatsConstructorBridge

/-! Use the generated constructor questions to recover the actual
    refinement and contract clauses on the returned value. -/
namespace Makoto.S1.HostLive.StaticFlow.StatsRun
open Schema Raw Full EchoLock.Record StatsConstructor
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000

variable {p : Schema.Program} {g : Func} {args : List Full.Value} {c : Plan}
  {s t : Store} {a : Stmt} {rows : EchoStats.Rows}

private def localStep (p : Schema.Program) (g : Func) (s : Store) (a : Stmt) : Option Store :=
  match a.kind with
  | .Let .. =>
    match Calls.inside g s a.kind with
    | .ok ⟨out,⟨false,0,true,false,false,false,false⟩,none⟩ =>
      if typed p g out then some out else none
    | _ => none
  | _ => none

private theorem atomic (ran : localStep p g s a = some t) : Exec p g [a] s t 1 := by
  unfold localStep at ran
  split at ran <;> try contradiction
  rename_i _ _ kind
  split at ran <;> try contradiction
  rename_i out step
  split at ran <;> try contradiction
  rename_i fit
  cases ran
  exact .atom (by rw [kind]; trivial) step fit

def construct (p : Schema.Program) (g : Func) : Bool :=
  (StatsConstructor.plan p g).any fun c =>
    decide (c.refined = 2 ∧ c.result = EchoLock.stats 0 0) &&
    (Calls.prepare p g []).any fun s => g.body.any fun
      | [a,b,⟨.Return op,_,_⟩] =>
        (localStep p g s a).any fun r =>
        (localStep p g r b).any fun t =>
        (StatsTrace.returned t op).any fun last =>
          decide (last.1 = c.result) && typed p g last.2 &&
          Calls.finish p (Calls.boot g 15 last.2 budget) last.1
      | _ => false

private theorem validConstructor [Goal.Meaning] (plan : StatsConstructor.plan p g = some c)
    (made : PairQuestions.goals p g = some rows) (valid : ∀ q ∈ rows, q.goal.Valid p) :
    AllValid p c.questions := by
  have produced : StatsConstructor.goals p g = some c.questions := by
    simp [StatsConstructor.goals,plan]
  simp only [PairQuestions.goals,PairQuestions.constructor,produced,Option.bind_eq_bind,
    Option.bind_some,Option.pure_def,Option.bind_eq_some_iff,Option.some.injEq] at made
  obtain ⟨_,same,_,_,rfl⟩ := made
  cases same
  intro q mem
  exact valid ⟨decide (q.kind = .refinement),q.goal⟩
    ((List.mergeSort_perm _ _).mem_iff.mpr (List.mem_map.mpr ⟨q,mem,rfl⟩))

def Constructed [Goal.Meaning] (p : Schema.Program) (g : Func)
    (t : Store) (v : Full.Value) : Prop :=
  v = EchoLock.stats 0 0 ∧ Goal.Promises p g [] t v ∧ StatsRefinement.Valid p 2 v ∧
    ∀ clause ∈ g.ensures, satisfied v clause = some true

theorem create [Goal.Meaning] (idx : p.fns[15]? = some g)
    (ok : construct p g = true) (made : PairQuestions.goals p g = some rows)
    (valid : ∀ q ∈ rows, q.goal.Valid p) : Runs p 15 [] 3 (Constructed p g) := by
  simp only [construct,Option.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨c,plan,⟨refined,zero⟩,s,prep,body,code,ok⟩ := ok
  split at ok <;> try contradiction
  rename_i a b op site sp
  simp only [Option.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨r,first,t,second,⟨v,u⟩,read,⟨eq,fit⟩,finish⟩ := ok
  change v = c.result at eq
  subst v
  have run := Exec.append (atomic first) (atomic second)
  have decl := StatsConstructor.checked plan
  have noViews : Calls.viewsOf g = [] := by rw [Calls.viewsOf,decl.params]; rfl
  have proved := validConstructor plan made valid
  obtain ⟨good,claims⟩ := (checked_iff plan).mp proved
  have ty : Static.Has p false g.ret c.result := by rw [decl.ret]; exact good.1
  have post : Constructed p g u c.result :=
    ⟨zero,(resultPromise plan proved ty).mpr rfl,by rw [← refined]; exact good,claims⟩
  intro input obs w b' depth limit n enough
  let q : StatsTrace.Request :=
    ⟨p,g,15,input,obs,w,b',limit,Constructed p g,idx,noViews⟩
  exact StatsTrace.lifted (q := q) (arg := op) (site := site) (sp := sp)
    (xs := [a] ++ [b]) (s := s) (t := t) (u := u) (v := c.result)
    code prep run read fit finish post depth enough

#print axioms create
end Makoto.S1.HostLive.StaticFlow.StatsRun
