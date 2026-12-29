import ThreadQuestionFacts

/-! A nullary constructor call appends four facts without emitting any
    obligations at the call site. Their truth on the actual returned
    object is equivalent to the decision for the callee. -/
namespace Makoto.S1.Raw.Full.ThreadQuestions
open Schema Goal
set_option autoImplicit false
set_option maxHeartbeats 5000000

def replyName (c : StatsConstructor.Plan) (n : Nat) : Term :=
  .var (.free n (.Struct c.layout.base))

def createdFacts (c : StatsConstructor.Plan) (n : Nat) : List Term :=
  let a := replyName c n
  [StatsRefinement.condition c.layout a,StatsRefinement.invariant c.layout a,
    PairQuestions.equal c.layout a c.expectedFirst c.expectedSecond,(replyName c (n+1)).eq a]

/-- Install the same logical object into the reply and destination names. -/
def install (ρ : Valuation) (n : Nat) (c : StatsConstructor.Plan) : Valuation :=
  let a := (Ty.Struct c.layout.base,StatsConstructor.imageOf c)
  ρ.fill n [a,a]

variable {p : Program} {f g : Func} {σ : Sym} {c : StatsConstructor.Plan}
  {site j n d : Nat} {vers : List Nat} {out : Out} {ρ : Valuation}

theorem createdFrame (ok : created p f site n vers σ d c = some out) :
    ∃ decl k τ, f.locals[d]? = some decl ∧ decl.ty = .Refined c.refined ∧ vers[d]? = some k ∧
      StatsRefinement.recognize p c.refined = some c.layout ∧
      out.next = some τ ∧ out.exits = [] ∧ out.goals = [] ∧ out.used = 2 ∧ out.vers = vers.set d (k+1) ∧
      τ.binders = σ.binders ++ [⟨n,.Struct c.layout.base,.reply site⟩,
        ⟨n+1,.Struct c.layout.base,.version d k⟩] ∧
      τ.facts = σ.facts ++ createdFacts c n ∧ τ.cur = σ.cur.set d (some (replyName c (n+1))) := by
  simp only [created,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq] at ok
  obtain ⟨decl,slot,_,ty,k,version,_,recognized,rfl⟩ := ok
  exact ⟨decl,k,_,slot,ty,version,recognized,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem installTyped [Meaning] (read : StatsConstructor.plan p g = some c) (typed : Typed p ρ) :
    Typed p (install ρ n c) ∧ Agree n ρ (install ρ n c) := by
  refine ⟨typed.fill ?_,Agree.fill⟩
  simp [StatsConstructor.fit (StatsConstructor.checked read).recognized]

variable [Meaning]

theorem installed :
    (replyName c n).val p (install ρ n c) = StatsConstructor.imageOf c ∧
    (replyName c (n+1)).val p (install ρ n c) = StatsConstructor.imageOf c := by
  simp [install,replyName,Valuation.fill]

/-- No interpretation of the input facts is needed. This test concerns
    only the facts appended at the call, under any valuation representing
    the two fresh names by the actual value. -/
theorem createdFacts_iff (read : StatsConstructor.plan p g = some c)
    (reply : (replyName c n).val p ρ = StatsConstructor.imageOf c)
    (dest : (replyName c (n+1)).val p ρ = StatsConstructor.imageOf c) :
    (∀ h ∈ createdFacts c n, h.holds p ρ) ↔ StatsConstructor.verdict p g = some true := by
  have ck := StatsConstructor.checked read
  have seen : Sees ((replyName c n).val p ρ) (StatsRefinement.value c.layout c.first c.second) := by
    rw [reply]
    exact StatsRefinement.seenValue ..
  simp only [createdFacts,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,
    StatsRefinement.condition_iff ck.recognized seen,StatsRefinement.invariant_iff seen,
    StatsRefinement.pair_iff ck.recognized,ck.left,ck.right,true_and]
  simp [PairQuestions.equal,reply,dest,StatsConstructor.imageOf,StatsConstructor.verdict,read,Image.int]

theorem created_iff (read : StatsConstructor.plan p g = some c)
    (ok : created p f site n vers σ d c = some out) (old : σ.low n = true)
    {τ : Sym} (next : out.next = some τ) :
    (∀ h ∈ τ.facts, h.holds p (install ρ n c)) ↔
      (∀ h ∈ σ.facts, h.holds p ρ) ∧ StatsConstructor.verdict p g = some true := by
  obtain ⟨_,_,_,_,_,_,_,eq,_,_,_,_,_,facts,_⟩ := createdFrame ok
  rw [next] at eq
  cases eq
  rw [facts,List.forall_mem_append]
  have both := installed (p := p) (n := n) (ρ := ρ) (c := c)
  rw [createdFacts_iff read both.1 both.2]
  apply and_congr_left
  intro _
  have same : Agree n ρ (install ρ n c) := Agree.fill
  have iff : ∀ h ∈ σ.facts, h.holds p ρ ↔ h.holds p (install ρ n c) :=
    fun h mem => Term.sameHolds (List.all_eq_true.mp (Bool.and_eq_true_iff.mp old).1 h mem) same
  exact ⟨fun hs h mem => (iff h mem).mpr (hs h mem),fun hs h mem => (iff h mem).mp (hs h mem)⟩

variable {dst : Option Nat} {args : List Arg} {entry : List (Option Term)}

omit [Meaning] in
theorem constructorShape (index : p.fns[j]? = some g) (plain : g.intrinsic = none)
    (ok : call p f entry site n vers σ dst j args = some out) :
    ∃ d c, dst = some d ∧ args = [] ∧ StatsConstructor.plan p g = some c ∧
      created p f site n vers σ d c = some out := by
  simp only [call,Option.bind_eq_bind,Option.bind_eq_some_iff,index,Option.some.injEq] at ok
  obtain ⟨_,rfl,ok⟩ := ok
  rw [plain] at ok
  cases dst <;> simp only [Option.bind_eq_some_iff,Static.guarded,List.isEmpty_iff,reduceCtorEq] at ok
  obtain ⟨_,empty,c,read,made⟩ := ok
  exact ⟨_,c,rfl,empty,read,made⟩

/-- Execute the constructor selected by a projected call and use its
    actual result for both fresh variables. The old facts hold under
    the original valuation. The additional facts are equivalent to
    refinement validity and every interpreted result clause. -/
theorem createdCall (index : p.fns[j]? = some g) (plain : g.intrinsic = none)
    (ok : call p f entry site n vers σ dst j args = some out)
    (old : σ.low n = true) (typed : Typed p ρ) (facts : ∀ h ∈ σ.facts, h.holds p ρ) :
    ∃ d c τ result, dst = some d ∧ args = [] ∧ StatsConstructor.plan p g = some c ∧
      Calls.enter p j [] StatsConstructor.budget 3 = .success result ∧
      Calls.Ensures p j [] StatsConstructor.budget 3 result ∧ result.value = c.result ∧
      out.goals = [] ∧ out.next = some τ ∧ Typed p (install ρ n c) ∧ Agree n ρ (install ρ n c) ∧
      (d < σ.cur.length → ∃ a, τ.at d = some a ∧ a.val p (install ρ n c) = image result.value) ∧
      ((∀ h ∈ τ.facts, h.holds p (install ρ n c)) ↔
        StatsRefinement.Valid p c.refined result.value ∧
        ∀ clause ∈ g.ensures, StatsConstructor.satisfied result.value clause = some true) := by
  obtain ⟨d,c,rfl,rfl,read,made⟩ := constructorShape index plain ok
  obtain ⟨_,_,τ,_,_,_,_,next,_,empty,_,_,_,_,cur⟩ := createdFrame made
  obtain ⟨result,executed,actual⟩ := StatsConstructor.runs index (StatsConstructor.checked read)
  obtain ⟨fresh,earlier⟩ := installTyped (n := n) read typed
  refine ⟨d,c,τ,result,rfl,rfl,read,executed,Calls.ensured executed,actual,empty,next,fresh,earlier,?_,?_⟩
  · intro inside
    refine ⟨replyName c (n+1),by simp [Sym.at,cur,inside],?_⟩
    rw [actual,(installed (n := n) (c := c) (ρ := ρ) (p := p)).2]
    simp [StatsConstructor.imageOf,StatsConstructor.Plan.result,StatsRefinement.value,number,image,label]
  · have generated : StatsConstructor.goals p g = some c.questions := by simp [StatsConstructor.goals,read]
    rw [created_iff read made old next, and_iff_right facts,actual,
      StatsConstructor.verdict_iff generated,StatsConstructor.checked_iff read]

end Makoto.S1.Raw.Full.ThreadQuestions
