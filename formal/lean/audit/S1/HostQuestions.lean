import DataGoalGen
import HostSite
import ThreadQuestions
import HostQuestionRange
import HostQuestionFixed
import HostQuestionStatus

/-! Generate symbolic obligations through direct host calls. Ordinary
    leaf actions use the existing generator. A host request is admitted
    only with the decoded signature and the caller's effects. -/
namespace Makoto.S1.Raw.Full.HostQuestions
open Schema Goal
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable (p : Schema.Program) (f : Func) (entry : List (Option Term))

def expand (op : HostOp) (site first : Nat) (ts : List Term) (after : List (Option Term))
    (result : Term) (targets : Calls.Targets) (clauses : List Term) :
    Option (List Var × List Term) := do
  let [(i,some ⟨_,[]⟩)] := targets | none
  let [range,frame] := clauses | none
  let old ← ts[i]?
  let some current ← after[i]? | none
  let (lo,hi) ← endpoints ts current (HostDispatch.response op).2
  guard (Status.expected op ts current result = some range)
  guard (frame = originalFrame old current result lo hi)
  let w : Var := ⟨first,byteSlice,.window site⟩
  return ([w],range :: windowTerms old current result lo hi (.var w.name))

theorem expanded {op : HostOp} {site first : Nat} {ts : List Term}
    {after : List (Option Term)} {result : Term} {targets : Calls.Targets}
    {clauses hypotheses : List Term} {binders : List Var}
    (accepted : expand op site first ts after result targets clauses = some (binders,hypotheses)) :
    ∃ i l range old current lo hi,
      targets = [(i,some ⟨l,[]⟩)] ∧ ts[i]? = some old ∧ after[i]? = some (some current) ∧
      endpoints ts current (HostDispatch.response op).2 = some (lo,hi) ∧
      Status.expected op ts current result = some range ∧
      clauses = [range,originalFrame old current result lo hi] ∧
      binders = [⟨first,byteSlice,.window site⟩] ∧
      hypotheses = range :: windowTerms old current result lo hi (.var (.free first byteSlice)) := by
  unfold expand at accepted
  split at accepted <;> try contradiction
  rename_i i l
  split at accepted <;> try contradiction
  rename_i range frame
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at accepted
  obtain ⟨old,read,x,next,rest⟩ := accepted
  split at rest <;> try contradiction
  simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Static.guarded] at rest
  obtain ⟨⟨lo,hi⟩,ends,_,checked,_,same,eq⟩ := rest
  cases eq
  subst frame
  exact ⟨i,l,range,old,_,lo,hi,rfl,read,next,ends,checked,rfl,rfl,rfl⟩

def windowReply (op : HostOp) (site n : Nat) (vers : List Nat) (σ : Sym)
    (dst : Nat) (g : Func) (args : List Arg) : Option Out := do
  guard (apart args && g.requires.isEmpty && !g.mayDiverge && f.name.modName != "@builtin")
  let ts ← inputs p f σ g 0 g.params args
  let given := ts.map some
  let targets := muts 0 args
  let (last,rs,ws) ← outcome p f site n (some dst) g.ret
  let [(_,result)] := last | none
  let m := n + rs.length
  let (xs,hs,after) ← finalVars p g site ts m 0 targets given
  let clauses ← g.ensures.mapM fun c => render p ⟨after,given,some result,[]⟩ true c.prop
  let (fresh,more) ← match (HostDispatch.response op).2 with
    | .fixed _ => Fixed.expand p op site (m+xs.length) ts after result targets clauses
    | _ => expand op site (m+xs.length) ts after result targets clauses
  let (news,cur) ← writeBacks p f g ts m targets (σ.moved (valued args))
  let learned := ws ++ hs ++ more
  let news := news ++ last
  let ls := (news.map (·.1)).mergeSort fun a b => decide (a ≤ b)
  let m := m + xs.length + fresh.length
  guard (Goal.separate (news.map (·.1)) && learned.all (·.low m) && news.all (·.2.low m))
  let (ys,vers) ← renew f ls m vers
  let eqs ← news.mapM fun (l,t) => (renamed f m ls l).map (·.eq t)
  return ⟨some ⟨σ.binders ++ rs ++ xs ++ fresh ++ ys,σ.facts ++ learned ++ eqs,
    installed f m ls cur⟩,[],[],rs.length+xs.length+fresh.length+ls.length,vers⟩

/-- A read-only host call has no final referent. Check the only
    postcondition at the exact instantiation used by replyUsing. -/
def scalarClause (op : HostOp) (g : Func) (ts : List Term) (result : Term) : Option Term := do
  guard ((HostDispatch.response op).2 = .absent)
  let [c] := g.ensures | none
  let given := ts.map some
  let range ← render p ⟨given,given,some result,[]⟩ true c.prop
  guard (Status.expected op ts (.int 0) result = some range)
  return range

def hostReply (site n : Nat) (vers : List Nat) (σ : Sym)
    (dst : Nat) (g : Func) (args : List Arg) : Option Out := do
  let op ← HostDispatch.metadata g
  guard (HostSignatures.accepts op g)
  guard (g.effects.all fun e => f.effects.contains e)
  guard (HostLive.resultSlot f dst)
  match (HostDispatch.response op).2 with
  | .absent => do
    guard (muts 0 args).isEmpty
    let ts ← inputs p f σ g 0 g.params args
    let _ ← scalarClause p op g ts (.var (.free n g.ret))
    replyUsing p f entry (some ts) site n vers σ (some dst) g args []
  | _ => windowReply p f op site n vers σ dst g args

def direct (site n : Nat) (vers : List Nat) (σ : Sym)
    (dst i : Nat) (args : List Arg) : Option Out := do
  let g ← p.fns[i]?
  match g.intrinsic with
  | some (.Host _) => hostReply p f entry site n vers σ dst g args
  | none => do
    guard g.body.isSome
    replyUsing p f entry (inputs p f σ g 0 g.params args) site n vers σ (some dst) g args []
  | _ => Goal.action p f entry site (.Call (some dst) (.Fn i) args []) n vers σ

/-- The byte console calls have one read-only input and no result.
    Projecting away their output preserves every symbolic local. -/
def prints (g : Func) (name : String) (σ : Sym) (args : List Arg) : Bool :=
  g.name.modName == "@builtin" && g.name.name == name && g.body.isNone &&
  g.isPublic && !g.test && !g.mayDiverge && !g.clearRegisters && !g.inlineAlways &&
  g.contractCases.isEmpty && g.requires.isEmpty && g.ensures.isEmpty &&
  g.traitContract.isNone && g.decreases.isEmpty &&
  decide (g.ret = .Unit ∧ g.effects = [.Io] ∧ Effect.Io ∈ f.effects) &&
  (match g.params,g.locals,args with
   | [⟨0,.Ref⟩],[decl],[.Shared _] =>
     !decl.ghost && !decl.isMutable && decide (decl.ty = byteSlice) &&
     (inputs p f σ g 0 g.params args).isSome
   | _,_,_ => false)

def console (site n : Nat) (vers : List Nat) (σ : Sym)
    (i : Nat) (args : List Arg) : Option Out := do
  let g ← p.fns[i]?
  let accepted := match g.intrinsic with
    | some .PrintBytes => some (prints p f g "print_bytes" σ args)
    | some .EprintBytes => some (prints p f g "eprint_bytes" σ args)
    | _ => none
  match accepted with
  | some ok => guard ok; return {next := some σ,vers}
  | none => Goal.action p f entry site (.Call none (.Fn i) args []) n vers σ

theorem unchanged {site n i : Nat} {vers : List Nat} {σ : Sym} {g : Func} {args : List Arg}
    {out : Out} (found : p.fns[i]? = some g)
    (op : g.intrinsic = some .PrintBytes ∨ g.intrinsic = some .EprintBytes)
    (accepted : console p f entry site n vers σ i args = some out) :
    out = {next := some σ,vers} := by
  rcases op with h | h <;>
    simp [console,found,h,guard] at accepted <;>
    split at accepted <;> first | contradiction | simp_all

/- Enable handle projection only on a separate walk. Ordinary calls
    retain their original path and the same input interpretation. -/
variable (original : Option Func)

def dispatch (site n : Nat) (vers : List Nat) (σ : Sym)
    (dst : Option Nat) (i : Nat) (args : List Arg) : Option Out := do
  let g ← p.fns[i]?
  if let some src := original then
    if g.intrinsic.any ThreadQuestions.supported || (match g.ret with | .Refined _ => true | _ => false) then
      return ← ThreadQuestions.call p src entry site n vers σ dst i args
    if dst.isNone && g.body.isSome && g.locals.any (fun d => match d.ty with | .Shared _ => true | _ => false) then
      let os ← args.mapM fun | .Value x => some x | _ => none
      guard (ThreadQuestions.byValue p src σ i os)
      return {next := some (σ.moved os),vers}
  match dst with
  | none => console p f entry site n vers σ i args
  | some d => direct p f entry site n vers σ d i args

mutual
def stmt : Stmt → Nat → List Nat → Sym → Option Out
  | ⟨k,site,_⟩,n,vers,σ => if σ.low n then action site k n vers σ else none
def action (site : Nat) : StmtKind → Nat → List Nat → Sym → Option Out
  | .If c yes no,n,vers,σ => do
    let t ← Goal.operand σ c
    guard (stays c)
    let a ← block yes n vers (σ.assume (t.eq .yes))
    let b ← block no (n+a.used) a.vers (σ.assume (t.eq .no))
    let arms := a.next.toList.map (Arm.mk (t.eq .yes) (σ.facts.length+1)) ++
      b.next.toList.map (Arm.mk (t.eq .no) (σ.facts.length+1))
    let (next,k,vers) ← joined f (n+a.used+b.used) b.vers σ arms
    return ⟨next,a.exits ++ b.exits,a.goals ++ b.goals,a.used+b.used+k,vers⟩
  | .While head c invs dec body _,n,vers,σ =>
    let footprint := if original.isSome then ThreadQuestions.touches else id
    loop p f entry site (block head) c invs dec (block body) (modifiesAll (footprint head) ++ modifiesAll (footprint body))
      (summary (maskOfAll (footprint head)) (maskOfAll (footprint body))).pre.keeps n vers σ
  | .Switch o as,n,vers,σ => do
    let a ← Goal.operand σ o
    let ty ← tyOf f o
    guard (orderly (as.map (·.pattern)))
    let ts ← armTests p ty a [] (as.map (·.pattern))
    let b ← arms ty a (σ.moved [o]) as ts n vers
    let (next,k,vers) ← joined f (n+b.used) b.vers (σ.moved [o]) b.arms
    return ⟨next,b.exits,b.goals,b.used+k,vers⟩
  | .RangeCheck q lo hi a b,n,vers,σ => checkRange p f site n vers σ q lo hi a b
  | .Call dst (.Fn i) args [],n,vers,σ => dispatch p f entry original site n vers σ dst i args
  | .WithLock none q i args,n,vers,σ => do
    ThreadQuestions.withLock p (← original) site n vers σ q i args
  | .Spawn d i args,n,vers,σ => do
    ThreadQuestions.spawn p (← original) n vers σ d i args
  | k,n,vers,σ => Goal.action p f entry site k n vers σ
def block : List Stmt → Nat → List Nat → Sym → Option Out
  | [],_,vers,σ => some ⟨some σ,[],[],0,vers⟩
  | x::xs,n,vers,σ => do
    let a ← stmt x n vers σ
    match a.next with
    | none => guard xs.isEmpty; return a
    | some τ =>
      let b ← block xs (n+a.used) a.vers τ
      return ⟨b.next,a.exits ++ b.exits,a.goals ++ b.goals,a.used+b.used,b.vers⟩
/-- The arms of a `Switch` with their tests, from the state `σ` before them. -/
def arms (ty : Schema.Ty) (a : Term) (σ : Sym) : List SwitchArm → List Term → Nat → List Nat → Option Fork
  | [],_,_,vers => some {vers}
  | ⟨pat,body⟩::as,t::ts,n,vers => do
    let (τ,m,vers) ← enterArm p f ty a n vers (σ.assume t) pat
    let x ← block body (n+m) vers τ
    let y ← arms ty a σ as ts (n+m+x.used) x.vers
    return ⟨x.next.toList.map (Arm.mk t (σ.facts.length+1)) ++ y.arms,x.exits ++ y.exits,x.goals ++ y.goals,
      m+x.used+y.used,y.vers⟩
  | _,_,_,_ => none
end

/-- The obligations in the order of the walk. -/
def walk : Option (List Obligation) := do
  guard (f.params.zipIdx.all fun (param,i) => param.localId == i && decide (param.mode ≠ .Ghost))
  guard (f.params.length ≤ f.locals.length ∧ f.contractCases = [] ∧ f.traitContract.isNone ∧ f.intrinsic.isNone)
  let code ← f.body
  let first ← Goal.contract p f
  let σ ← Goal.start p f
  let (_,pre) ← suppose p σ.cur none f.requires σ
  let o ← block p f σ.cur original code f.params.length
    (List.replicate f.params.length 1 ++ List.replicate (f.locals.length - f.params.length) 0) pre
  guard (o.next.isNone && o.exits.isEmpty)
  let all := first ++ o.goals
  guard (all.all (·.closed p))
  return all

def projected : Option (List Obligation) := do
  guard (f.effects.contains .Thread && ThreadQuestions.zeros f && f.locals.all (fun d => !d.ghost))
  walk (ThreadQuestions.payloads p) (ThreadQuestions.erase p f) (some f)

/-- Keep every ordinary derivation. Only a refused body needs the
    additional call rule. The static checker remains independent. -/
def goals : Option (List Obligation) :=
  match Goal.goals p f with
  | some rows => some rows
  | none => (walk p f none <|> projected p f).map (·.mergeSort Obligation.before)

theorem retains {rows : List Obligation} (ordinary : Goal.goals p f = some rows) :
    goals p f = some rows := by
  simp only [goals,ordinary]

#print axioms retains
end Makoto.S1.Raw.Full.HostQuestions
