import DataGoalGen

/-! Independent enumeration of lemma declarations for comparison with
    Ukehi. These transcripts never grant facts to the package checker.
    That checker requires independent proofs of instantiated call laws. -/
namespace Makoto.S1.Raw.Full.Goal.LemmaQuestions
open Schema
set_option autoImplicit false
set_option maxHeartbeats 3000000

def asFunc (l : Lemma) : Func :=
  ⟨l.name,l.isPublic,false,false,false,[],l.params.map (⟨·,.Value⟩),.Unit,l.locals,
    l.requires,l.ensures,none,l.decreases,[],none,none,false,l.span⟩

def initial (p : Program) (l : Lemma) : Option Sym := do
  guard (l.params = List.range l.params.length ∧ l.params.length ≤ l.locals.length)
  let xs := params (l.locals.take l.params.length) 0
  let ws ← xs.mapM fun x => told p x.ty (.var x.name)
  return ⟨xs,ws.flatten,xs.map (fun x => some (.var x.name)) ++ List.replicate (l.locals.length-l.params.length) none⟩

/-- Guard arm-local facts at the join. Refuse escaping declarations. -/
def merge (σ : Sym) (test : Term) (left right : Sym) : Option Sym := do
  guard (left.cur = σ.cur ∧ right.cur = σ.cur ∧ left.binders = σ.binders ∧ right.binders = σ.binders)
  let mark := σ.facts.length + 1
  let yes := (left.facts.drop mark).map test.imp
  let no := (right.facts.drop mark).map test.not.imp
  return {σ with facts := σ.facts ++ [Term.anyOf [test,test.not]] ++ yes ++ no}

private def statement (p : Program) (i : Nat) (l : Lemma) (entry : List (Option Term)) (σ : Sym)
    (site : Nat) : GhostKind → Option (List Obligation × Sym)
  | .Assert c _ => do
    let ds ← defined p (σ.env entry) σ.scope c
    let t ← render p (σ.env entry) true c
    return (σ.duties (some site) ds ++ [σ.raise site .assertion t],σ.assume t)
  | .Let dst value => do
    let d ← l.locals[dst]?
    let some none := σ.cur[dst]? | none
    let ds ← defined p (σ.env entry) σ.scope value
    let v ← render p (σ.env entry) false value
    let x : Var := ⟨σ.binders.length,d.ty,.version dst 0⟩
    let a := Term.var x.name
    let ws ← told p d.ty a
    return (σ.duties (some site) ds,⟨σ.binders ++ [x],σ.facts ++ a.eq v :: ws,σ.cur.set dst (some a)⟩)
  | .LemmaCall j args => do
    guard (j = i ∧ l.decreases ≠ [])
    let (wd,snap) ← lemmaInputs p (σ.env entry) σ site (List.replicate l.locals.length none) l.params args
    let req ← demands p snap σ site l.requires
    let down ← falling p (asFunc l) entry site σ (asFunc l) snap.cur
    let facts ← l.ensures.mapM fun e => render p snap true e.prop
    return (wd ++ req ++ down,{σ with facts := σ.facts ++ facts})
  | _ => none

def steps (p : Program) (i : Nat) (l : Lemma) (entry : List (Option Term)) :
    Nat → Sym → List GhostStmt → Option (List Obligation × Sym)
  | _,σ,[] => some ([],σ)
  | 0,_,_::_ => none
  | n+1,σ,x::xs => do
    let (front,next) ← match x.kind with
      | .If c yes no => do
        let ds ← defined p (σ.env entry) σ.scope c
        let test ← render p (σ.env entry) true c
        let (a,left) ← steps p i l entry n (σ.assume test) yes
        let (b,right) ← steps p i l entry n (σ.assume test.not) no
        let joined ← merge σ test left right
        pure (σ.duties (some x.site) ds ++ a ++ b,joined)
      | k => statement p i l entry σ x.site k
    let (rest,last) ← steps p i l entry n next xs
    return (front ++ rest,last)

/-- End-of-declaration questions have no statement site and are kept
    after all body obligations, including recursive descent checks. -/
def goals (p : Program) (i : Nat) : Option (List Obligation) := do
  let l ← p.lemmas[i]?
  let body ← l.body
  let σ ← initial p l
  let (one,pre) ← suppose p σ.cur none l.requires σ
  let (two,_) ← suppose p σ.cur none l.ensures pre
  let (three,_) ← measure p σ.cur none pre l.decreases
  let (middle,final) ← steps p i l σ.cur 1024 pre body
  let claims ← l.ensures.mapM fun e => render p (final.env σ.cur) true e.prop
  let last := claims.map fun t => Obligation.mk none .lemmaLaw final.binders final.facts t
  return one ++ two ++ three ++ middle ++ last

theorem conclusion [Meaning] {p : Program} {i : Nat} {gs : List Obligation} {l : Lemma}
    (at' : p.lemmas[i]? = some l) (ok : goals p i = some gs)
    (proved : ∀ g ∈ gs, g.Valid p) :
    ∃ entry final : Sym, ∀ e ∈ l.ensures, ∃ t, render p (final.env entry.cur) true e.prop = some t ∧
      (Obligation.mk none .lemmaLaw final.binders final.facts t).Valid p := by
  simp only [goals,at',Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,rfl,_,_,σ,_,⟨_,pre⟩,_,⟨_,_⟩,_,⟨_,_⟩,_,⟨_,last⟩,_,claims,out,rfl⟩ := ok
  refine ⟨σ,last,fun e mem => ?_⟩
  have covered {α β : Type} {f : α → Option β} {xs : List α} {ys : List β} (h : xs.mapM f = some ys) :
      ∀ x ∈ xs, ∃ y ∈ ys, f x = some y := by
    induction xs generalizing ys with
    | nil => simp
    | cons a as ih =>
      simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at h
      obtain ⟨v,hv,vs,hvs,rfl⟩ := h
      intro x inside
      rcases List.mem_cons.mp inside with rfl | tail
      · exact ⟨v,.head _,hv⟩
      · obtain ⟨w,atw,hw⟩ := ih hvs x tail
        exact ⟨w,.tail _ atw,hw⟩
  obtain ⟨t,here,rendered⟩ := covered out e mem
  exact ⟨t,rendered,proved _ (List.mem_append_right _ (List.mem_map_of_mem (f :=
    fun t => Obligation.mk none .lemmaLaw last.binders last.facts t) here))⟩

#print axioms conclusion
end Makoto.S1.Raw.Full.Goal.LemmaQuestions
