import StatsConstructorPackage

/-! A caller receives a checked refined value from a nullary constructor
    and moves it into a source binding. The continuation receives both
    the exact object and its independent refinement interpretation. -/
namespace Makoto.S1.Raw.Full.Goal.Package.Consumer
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6000000

structure Prefix where
  index : Nat
  callSite : Nat
  bindSite : Nat
  target : Func
  build : StatsConstructor.Plan
  rest : Block
  extra : List LocalDecl

def inspect (p : Program) (f : Func) : Option Prefix := do
  let some (⟨.Call (some 0) (.Fn i) [] [],a,_⟩ :: ⟨.Let 1 (.Use (.Move 0)),b,_⟩ :: rest) := f.body
    | none
  let g ← p.fns[i]?
  let c ← StatsConstructor.plan p g
  let first :: second :: extra := f.locals | none
  guard (first.ty = .Refined c.refined ∧ second.ty = .Refined c.refined ∧
    first.ghost = false ∧ second.ghost = false)
  guard (f.params = [] ∧ f.contractCases = [] ∧ f.traitContract.isNone ∧ f.intrinsic.isNone)
  guard ((g.name.modName,g.name.name) ≠ (f.name.modName,f.name.name) ∧ g.requires.isEmpty ∧ g.mayDiverge = false)
  return ⟨i,a,b,g,c,rest,extra⟩

variable {p : Program} {f : Func} {h : Prefix} {s : Store}

structure Checked (p : Program) (f : Func) (h : Prefix) : Prop where
  body : ∃ x y, f.body = some
    (⟨.Call (some 0) (.Fn h.index) [] [],h.callSite,x⟩ ::
     ⟨.Let 1 (.Use (.Move 0)),h.bindSite,y⟩ :: h.rest)
  params : f.params = []
  slots : ∃ a b, f.locals = a :: b :: h.extra ∧ a.ty = .Refined h.build.refined ∧
    b.ty = .Refined h.build.refined ∧ a.ghost = false ∧ b.ghost = false
  found : p.fns[h.index]? = some h.target
  read : StatsConstructor.plan p h.target = some h.build
  diff : h.target ≠ f
  noPre : h.target.requires = []
  ends : h.target.mayDiverge = false

theorem checked (ok : inspect p f = some h) : Checked p f h := by
  unfold inspect at ok
  split at ok <;> try contradiction
  rename_i i a x b y rest body
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨g,fn,c,plan,ok⟩ := ok
  split at ok <;> try contradiction
  rename_i l t extra slots
  simp only [Option.bind_eq_some_iff,Static.guarded,Option.pure_def,Option.some.injEq,List.isEmpty_iff] at ok
  obtain ⟨_,decls,_,⟨params,_⟩,_,⟨ne,noPre,ends⟩,rfl⟩ := ok
  exact ⟨⟨x,y,body⟩,params,⟨l,t,slots,decls⟩,fn,plan,fun eq => ne (by change g = f at eq; rw [eq]),noPre,ends⟩

def prefixSlots (h : Prefix) : List Value :=
  empty :: h.build.result :: List.replicate h.extra.length empty

theorem moved (f : Func) (s : Store) (c : StatsConstructor.Plan) (xs : List Value)
    (same : s.locals = c.result :: empty :: xs) :
    ∃ t, Calls.inside f s (.Let 1 (.Use (.Move 0))) = .ok {data := t} ∧
      t.locals = empty :: c.result :: xs := by
  simp only [Calls.inside,perform,compute,bindOk,mustOk,pureOk,Prod.exists]
  let t := {s with locals := empty :: empty :: xs, tickets := s.tickets.filter (·.dst != 0)}
  refine ⟨{t with locals := empty :: c.result :: xs, tickets := t.tickets.filter (·.dst != 1)},
    ⟨c.result,t,?_,_,?_,rfl⟩,rfl⟩
  all_goals simp [readOperand,load,assign,locate,get,resolve,patch,guard,t,Store.replace,
    StatsConstructor.Plan.result,StatsRefinement.value,empty,number,Value.owners,Kind.owns,Value.live,Value.every,filled,same]

variable [Meaning] {Q : Store → Value → Prop}

/-- A continuation over the exact bound value, for any source declared
    with this constructor and the two checked destination types. -/
theorem binding (L : Logic p f Q) {code : Block}
    (ok : inspect p f = some h) (valid : StatsConstructor.AllValid p h.build.questions)
    (body : f.body = some code) (within : ∀ i ∈ calleesIn code, L.may i)
    (later : ∀ w, machine.rest w = h.rest → (∀ i ∈ calleesIn h.rest, L.may i) →
      StatsRefinement.Valid p h.build.refined h.build.result →
      ∀ u, u.locals = prefixSlots h → typed p f u = true → ∀ n, L.Go n [.block w] u) :
    ∀ n, L.Go n [.block (machine.start code)] (loaded f []) := by
  have ck := checked ok
  have pk := StatsConstructor.checked ck.read
  obtain ⟨x,y,body'⟩ := ck.body
  rw [body] at body'
  cases body'
  let code : Block := ⟨.Call (some 0) (.Fn h.index) [] [],h.callSite,x⟩ ::
    ⟨.Let 1 (.Use (.Move 0)),h.bindSite,y⟩ :: h.rest
  have here := within h.index (by simp [calleesIn,callees])
  have there : ∀ i ∈ calleesIn h.rest, L.may i :=
    fun i inside => within i (by simp [calleesIn,callees,inside])
  obtain ⟨_,_,_,_,_,_,_,_,present⟩ := pk.body
  intro n state top
  refine L.call (site := h.callSite) (span := x) (dst := some 0) (args := []) (next := ⟨code,1⟩)
    top rfl ck.found (by rw [present]; rfl) here ?_
  intro vs looks back t given
  rw [pk.params] at given
  change some ([],[],[],loaded f []) = some (vs,looks,back,t) at given
  cases given
  refine ⟨by simp [Requires,Within,ck.noPre],fun _ => ⟨ck.ends,fun bad => (ck.diff bad).elim⟩,?_⟩
  intro v r u ty _ _ promise delivered shape n' state' step top'
  have exactValue := (StatsConstructor.resultPromise ck.read valid ty).mp promise
  subst v
  have real := (StatsConstructor.exactPromise ck.read valid ty promise).1
  obtain ⟨views,w,restored,z,stored,same⟩ := delivered
  change some (loaded f []) = some w at restored
  cases restored
  obtain ⟨a,b,slots,_⟩ := ck.slots
  simp [loaded,slots,Store.replace,guard,List.replicate_succ] at stored
  subst z
  obtain ⟨t,mov,after⟩ := moved f u h.build (List.replicate h.extra.length empty) same
  have go : L.Go n' [.block ⟨code,1⟩] u := by
    have found : machine.fetch ⟨code,1⟩ = some (⟨.Let 1 (.Use (.Move 0)),h.bindSite,y⟩,⟨code,2⟩) := rfl
    refine instruct found (by simp) (by simp [mov]) ?_
      (by rintro d z ran eq; rw [mov] at ran; cases ran; cases eq)
    intro d ran _ typed'
    rw [mov] at ran
    cases ran
    exact ⟨[.block ⟨code,2⟩],rfl,fun m _ => later _ rfl there real t after typed' m⟩
  exact go state' top'

end Makoto.S1.Raw.Full.Goal.Package.Consumer
