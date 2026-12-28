import StatsConstructorVerdict
import DataGoalRule

/-! Interoperation with the original call postcondition. A recognized
    constructor supplies exact equations for both result fields. When
    its questions hold, these equations determine the complete value and
    entail the independently interpreted refinement. -/
namespace Makoto.S1.Raw.Full.StatsConstructor
open Schema Goal StatsRefinement
set_option autoImplicit false
set_option maxHeartbeats 3000000

variable [Meaning] {p : Program} {f : Func} {c : Plan} {l : Layout} {i j : Nat}
variable {e : Spec} {w : View} {x y r s : Int} {v : Value} {t : Store} {args : List Value}

/-- Compatibility only. The original evaluator uses a dummy value for a
    coercion. No implication to the real comparison follows from this. -/
private theorem dummy (ok : resultField l i j e = true) :
    mean p w e = .unit := by
  unfold resultField at ok
  split at ok <;> try contradiction
  simp [mean,Image.unit]

private theorem compatible (ok : resultOrder l i e = true) :
    (mean p w e).yes := by
  unfold resultOrder at ok
  split at ok <;> try contradiction
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
  rw [mean,dummy a,dummy b]
  simp [meanBinary,intOp,judgedYes,compared]

private theorem literalEq (ok : equation l i j e = some x)
    (slot : w.result.children[j]? = some (.int y)) :
    (mean p w e).yes ↔ y = x := by
  unfold equation at ok
  split at ok <;> try contradiction
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨_,valid,num⟩ := ok
  simp [guard] at valid
  obtain ⟨_,rfl,_⟩ := valid
  simp [mean,meanBinary,judgedYes,slot,(literal_ok num).1,isBool,Static.strip,Image.int]

private theorem equations {cs : List Clause} (ok : contract l i cs = some (x,y))
    (pair : w.result = .node .record [.int r,.int s]) :
    (∀ a ∈ cs, (mean p w a.prop).yes) ↔ r = x ∧ s = y := by
  unfold contract at ok
  split at ok <;> try contradiction
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨_,_,_,pred,_,first,_,second,rfl,rfl⟩ := ok
  simp [guard] at pred
  have a := literalEq (p := p) (w := w) (y := r) first (by rw [pair]; rfl)
  have b := literalEq (p := p) (w := w) (y := s) second (by rw [pair]; rfl)
  simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,compatible pred,true_and]
  rw [mean]
  simp only [meanBinary,judgedYes,a,b]

theorem resultPromise (ok : plan p f = some c) (valid : AllValid p c.questions)
    (typed : Static.Has p false f.ret v) :
    Promises p f args t v ↔ v = c.result := by
  have ck := checked ok
  rw [ck.ret] at typed
  obtain ⟨r,s,rfl,_⟩ := (typed_iff ck.recognized).mp typed
  obtain ⟨_,eq1,eq2⟩ := (validity_iff ck.recognized ck.left ck.right).mp valid
  unfold Promises Post
  rw [equations (r := r) (s := s) ck.clauses (by simp [StatsRefinement.value,number,image,label])]
  simp [Plan.result,StatsRefinement.value,number,eq1,eq2]

/-- Any typed return satisfying the original postcondition has the actual
    invariant. The proof also recovers the exact meaning of each clause. -/
theorem exactPromise (ok : plan p f = some c) (valid : AllValid p c.questions)
    (typed : Static.Has p false f.ret v) (post : Promises p f args t v) :
    Valid p c.refined v ∧ ∀ a ∈ f.ensures, satisfied v a = some true := by
  rw [(resultPromise ok valid typed).mp post]
  exact (checked_iff ok).mp valid

private theorem next {Q : Store → Value → Prop} {L : Logic p f Q}
    {w next : Window} {n : Nat} {s t : Store} {l site : Nat} {rv : Rvalue} {sp : Span}
    (found : machine.fetch w = some (⟨.Let l rv,site,sp⟩,next))
    (done : Calls.inside f s (.Let l rv) = .ok {data := t})
    (later : ∀ n, L.Go n [.block next] t) :
    L.Go n [.block w] s := by
  refine instruct found (by simp) (by simp [done]) ?_ (by rintro d z ran eq; rw [done] at ran; cases ran; cases eq)
  intro d ok _ _
  rw [done] at ok
  cases ok
  exact ⟨[.block next],rfl,fun n _ => later n⟩

/-- A proof in the same abstract logic used for calls at any fuel and for
    total calls. The local store is the actual freshly loaded activation. -/
theorem logic {Q : Store → Value → Prop} (L : Logic p f Q) {code : Block}
    (ok : plan p f = some c) (valid : AllValid p c.questions) (body : f.body = some code)
    (good : Suits p f args) (post : ∀ t v, Promises p f args t v → Q t v) :
    ∀ n, L.Go n [.block (machine.start code)] (loaded f args) := by
  have ck := checked ok
  have inputs : args = [] := by
    have count := good.count
    simpa [ck.params] using count
  subst args
  have slots := ck.slots
  have len : f.locals.length = 2 := by
    unfold locals at slots
    split at slots <;> try contradiction
    rename_i shape
    rw [shape]
    rfl
  have init : loaded f [] = firstStore := by simp [loaded,len,firstStore]
  have typed : Static.Has p false f.ret c.result := by
    rw [ck.ret]
    exact ((checked_iff ok).mp valid).1.1
  have last := post firstStore c.result ((resultPromise ok valid typed).mpr rfl)
  obtain ⟨a,b,k,sa,sb,sc,one,two,codeEq⟩ := ck.body
  rw [body] at codeEq
  let construct := Stmt.mk (.Let 0 (.Struct c.layout.base
    [.Const (.Int a c.layout.word),.Const (.Int b c.layout.word)])) k sa
  let coerce := Stmt.mk (.Let 1 (.Coerce (.Move 0))) c.introSite sb
  let ret := Stmt.mk (.Return (some (.Move 1))) c.returnSite sc
  have create : Calls.inside f firstStore construct.kind = .ok {data := middle c} := by
    have read : readAll firstStore [.Const (.Int a c.layout.word),.Const (.Int b c.layout.word)] =
        some ([number c.first c.layout.word,number c.second c.layout.word],firstStore) := by
      simp [readAll,readOperand,one,two]
    simp only [construct,Calls.inside,perform,compute,read,bindOk,mustOk,pureOk,Prod.exists,Option.some.injEq,Prod.mk.injEq]
    refine ⟨_,_,⟨_,_,⟨rfl,rfl⟩,rfl,rfl⟩,_,?_,rfl⟩
    simp [assign,locate,get,resolve,patch,guard,firstStore,middle,Store.replace,Plan.result,
      StatsRefinement.value,empty,number,Value.owners,Kind.owns,Value.live,Value.every,filled]
  have moved : Calls.inside f (middle c) coerce.kind = .ok {data := finalStore c} := by
    simp only [coerce,Calls.inside,perform,compute,bindOk,mustOk,pureOk,Prod.exists]
    refine ⟨c.result,firstStore,?_,_,?_,rfl⟩
    all_goals simp [readOperand,load,assign,locate,get,resolve,patch,guard,firstStore,middle,finalStore,Store.replace,Plan.result,
      StatsRefinement.value,empty,number,Value.owners,Kind.owns,Value.live,Value.every,filled]
  have returned : Calls.inside f (finalStore c) ret.kind =
      .ok {data := firstStore,result := some c.result} := by
    simp only [ret,Calls.inside,perform,bindOk,mustOk,pureOk,Prod.exists]
    refine ⟨c.result,firstStore,?_,rfl⟩
    simp [readOperand,load,locate,get,resolve,guard,firstStore,finalStore,Store.replace,Plan.result,
      StatsRefinement.value,number,Value.live,Value.every,filled]
  have codeDef : code = [construct,coerce,ret] := Option.some.inj codeEq
  have first : machine.fetch (machine.start code) = some (construct,⟨code,1⟩) := by rw [codeDef]; rfl
  have second : machine.fetch ⟨code,1⟩ = some (coerce,⟨code,2⟩) := by rw [codeDef]; rfl
  have third : machine.fetch ⟨code,2⟩ = some (ret,⟨code,3⟩) := by rw [codeDef]; rfl
  rw [init]
  intro n
  refine next first create (fun _ => next second moved (fun _ => ?_))
  refine instruct third (by simp [ret]) (by simp [returned]) (by simp [returned]) ?_
  intro d z ran result _
  rw [returned] at ran
  cases ran
  cases result
  exact last

end Makoto.S1.Raw.Full.StatsConstructor
