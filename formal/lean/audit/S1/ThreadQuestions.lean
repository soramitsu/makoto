import PairQuestionFacts

/-! The logical carriers used by task and atomic questions. A handle
    has carrier Unit. This projection cannot distinguish ownership,
    identity or scheduler states. Those checks remain separate. -/
namespace Makoto.S1.Raw.Full.ThreadQuestions
open Schema Goal Goal.Package
set_option autoImplicit false
set_option maxHeartbeats 5000000

def carrier (p : Program) : Ty → Ty
  | .Task _ | .Shared _ | .Mutex _ | .Atomic _ => .Unit
  | .Option a => .Option (carrier p a)
  | .Refined i => match StatsRefinement.recognize p i with
    | some l => .Struct l.base
    | none => .Refined i
  | ty => ty

def erase (p : Program) (f : Func) : Func :=
  {f with ret := carrier p f.ret, locals := f.locals.map fun d => {d with ty := carrier p d.ty}}

def payloads (p : Program) : Program :=
  {p with types := p.types.map fun
    | .Enum d => .Enum {d with payloads := d.payloads.map (·.map (carrier p))}
    | ty => ty}

/- For the loop frame calculation, a spawn moves its arguments
    and sets a destination. A locked call can change the protected
    root. Actual symbolic execution uses the original instructions. -/
mutual
def touch : Stmt → Stmt
  | ⟨k,site,sp⟩ => ⟨match k with
    | .Spawn d j args => .Call (some d) (.Fn j) (args.map .Value) []
    | .WithLock d q j args => .Call d (.Fn j) (.Mut q :: args) []
    | .If c yes no => .If c (touches yes) (touches no)
    | .While head c invs dec body flag => .While (touches head) c invs dec (touches body) flag
    | .Switch c as => .Switch c (touchArms as)
    | other => other,site,sp⟩
def touches : List Stmt → List Stmt
  | [] => []
  | a::as => touch a :: touches as
def touchArms : List SwitchArm → List SwitchArm
  | [] => []
  | ⟨pat,body⟩::as => ⟨pat,touches body⟩::touchArms as
end

def zeros (f : Func) : Bool :=
  f.body.isSome && f.intrinsic.isNone && f.requires.isEmpty && f.ensures.isEmpty &&
  f.contractCases.isEmpty && f.traitContract.isNone && f.decreases.isEmpty

def byValue (p : Program) (f : Func) (σ : Sym) (i : Nat) (args : List Operand) : Bool := Id.run do
  let some g := p.fns[i]? | return false
  return decide ((args.flatMap operandMoves).Nodup) && zeros g && !g.mayDiverge && g.ret == .Unit && (g.effects.all fun e => f.effects.contains e) &&
    g.params.length == args.length && g.params.zipIdx.all fun (q,k) =>
      q.localId == k && q.mode == .Value && (g.locals[k]?).any fun d =>
        (args[k]?).any fun o => tyOf f o == some d.ty && (Goal.operand σ o).isSome &&
          match d.ty,o with
          | .Shared _,.Move _ => true
          | .Int _,.Copy _ | .Int _,.Const _ => true
          | _,_ => false

def spawn (p : Program) (f : Func) (n : Nat) (vers : List Nat) (σ : Sym)
    (d j : Nat) (args : List Operand) : Option Out := do
  guard (byValue p f σ j args && f.effects.contains .Thread)
  let dst ← f.locals[d]?
  guard (dst.ty = .Option (.Task .Unit))
  let k ← vers[d]?
  let ty := Ty.Option .Unit
  let x : Var := ⟨n,ty,.version d k⟩
  let ws ← wf p ty (.var x.name)
  let next := (σ.moved args).cur.set d (some (.var x.name))
  return ⟨some ⟨σ.binders ++ [x],σ.facts ++ ws,next⟩,[],[],1,vers.set d (k+1)⟩

def entered (l : StatsRefinement.Layout) (σ : Sym) (site n : Nat) : Sym :=
  let x : Var := ⟨n,.Struct l.base,.logical site "@lock_in"⟩
  ⟨σ.binders ++ [x],σ.facts ++ [StatsRefinement.condition l (.var x.name)],σ.cur⟩

def locked (l : StatsRefinement.Layout) (site n : Nat) (vers : List Nat) (σ : Sym) : Out :=
  let u := entered l σ site n
  let a := Term.var (.free n (.Struct l.base))
  let x : Var := ⟨n+1,.Struct l.base,.logical site "@lock_out"⟩
  let b := Term.var x.name
  let facts := u.facts ++ [StatsRefinement.condition l b,StatsRefinement.invariant l b]
  ⟨some ⟨u.binders ++ [x],facts,σ.cur⟩,[],[u.raise site .assertion (StatsRefinement.invariant l a)],2,vers⟩

def withLock (p : Program) (f : Func) (site n : Nat) (vers : List Nat) (σ : Sym)
    (q : Place) (j : Nat) (args : List Arg) : Option Out := do
  let ⟨m,[.Deref]⟩ := q | none
  let .Shared (.Mutex (.Refined i)) := (← f.locals[m]?).ty | none
  let l ← StatsRefinement.recognize p i
  let g ← p.fns[j]?
  let [.Shared ⟨a,[]⟩,.Shared ⟨b,[]⟩] := args | none
  guard ((σ.at m).isSome && (σ.at a).isSome && (σ.at b).isSome && f.effects.contains .Thread)
  guard ((← f.locals[a]?).ty = .Int l.word ∧ (← f.locals[b]?).ty = .Int l.word)
  guard (PairQuestions.plain g)
  let _ ← PairQuestions.forwarding p l i g (← g.body)
  return locked l site n vers σ

/-- Read result and argument types before projecting any handle. -/
def supported : Intrinsic → Bool
  | .Sync .AtomicLoad | .Sync .AtomicFetchAddWrap | .Sync .AtomicNew | .Sync .TaskCurrent
  | .Sync .MutexNew | .Sync .TaskDetach | .Sync .TaskPark | .Sync .TaskUnpark
  | .Heap .SharedClone | .Heap .SharedTryNew => true
  | _ => false

def signature (g : Func) (op : Intrinsic) : Bool :=
  let types := g.locals.map (·.ty)
  let modes := g.params.map (·.mode)
  let shape := fun (ts : List Ty) (ms : List ParamMode) (r : Ty) (es : List Effect) =>
    decide (types = ts ∧ modes = ms ∧ g.ret = r ∧ g.effects = es)
  let word := Ty.Int .U64
  let atom := Ty.Atomic word
  match op,types with
  | .Sync .AtomicLoad,_ => shape [atom] [.Ref] word [.Thread]
  | .Sync .AtomicFetchAddWrap,_ => shape [atom,word] [.Ref,.Value] word [.Thread]
  | .Sync .AtomicNew,_ => shape [word] [.Value] atom [.Thread]
  | .Sync .MutexNew,[.Refined i] => shape [.Refined i] [.Value] (.Mutex (.Refined i)) []
  | .Sync .TaskCurrent,_ => shape [] [] word [.Thread]
  | .Sync .TaskDetach,_ => shape [.Task .Unit] [.Value] .Unit [.Thread]
  | .Sync .TaskPark,_ => shape [word] [.Value] (.Int .I64) [.Thread]
  | .Sync .TaskUnpark,_ => shape [word] [.Value] .Unit [.Thread]
  | .Heap .SharedClone,[.Shared a] => shape [.Shared a] [.Ref] (.Shared a) []
  | .Heap .SharedTryNew,[a] => shape [a] [.Value] (.Option (.Shared a)) [.Alloc]
  | _,_ => false

def arguments (f : Func) (σ : Sym) (g : Func) : Nat → List Param → List Arg → Option (List Term)
  | _,[],[] => some []
  | k,q::qs,a::as => do
    guard (q.localId = k)
    let ty := (← g.locals[k]?).ty
    let t ← match q.mode,a with
      | .Value,.Value o => do
        guard (tyOf f o = some ty)
        guard (match ty,o with | .Int _,_ | _,.Move _ => true | _,_ => false : Bool)
        Goal.operand σ o
      | .Ref,.Shared ⟨l,[]⟩ => do
        guard ((← f.locals[l]?).ty = ty)
        σ.at l
      | .Ref,.Shared ⟨l,[.Deref]⟩ => do
        guard ((← f.locals[l]?).ty = .Shared ty)
        σ.at l
      | _,_ => none
    return t :: (← arguments f σ g (k+1) qs as)
  | _,_,_ => none

def created (p : Program) (f : Func) (site n : Nat) (vers : List Nat) (σ : Sym) (d : Nat)
    (c : StatsConstructor.Plan) : Option Out := do
  guard ((← f.locals[d]?).ty = .Refined c.refined)
  let ty := Ty.Struct c.layout.base
  let ret : Var := ⟨n,ty,.reply site⟩
  let k ← vers[d]?
  let dest : Var := ⟨n+1,ty,.version d k⟩
  let r := Term.var ret.name
  let v := Term.var dest.name
  let hs := [StatsRefinement.condition c.layout r,StatsRefinement.invariant c.layout r,
    PairQuestions.equal c.layout r c.expectedFirst c.expectedSecond,v.eq r]
  guard (StatsRefinement.recognize p c.refined = some c.layout)
  return ⟨some ⟨σ.binders ++ [ret,dest],σ.facts ++ hs,σ.cur.set d (some v)⟩,[],[],2,vers.set d (k+1)⟩

def call (p : Program) (f : Func) (entry : List (Option Term)) (site n : Nat)
    (vers : List Nat) (σ : Sym) (dst : Option Nat) (j : Nat) (args : List Arg) : Option Out := do
  let g ← p.fns[j]?
  match g.intrinsic with
  | some op => do
    guard (supported op && signature g op && g.name.modName == "@builtin" && g.body.isNone && !g.mayDiverge &&
      g.requires.isEmpty && g.ensures.length == 1 && g.ensures.all (fun e => e.origin == .Intrinsic) &&
      g.contractCases.isEmpty && g.traitContract.isNone && g.decreases.isEmpty &&
      g.effects.all fun e => f.effects.contains e)
    let compatible : Bool := match dst with
      | some d => (f.locals[d]?).any (·.ty == g.ret)
      | none => g.ret == .Unit
    guard compatible
    replyUsing p (erase p f) entry (arguments f σ g 0 g.params args) site n vers σ dst (erase p g) args []
  | none => do
    let some d := dst | none
    guard args.isEmpty
    created p f site n vers σ d (← StatsConstructor.plan p g)

variable {p : Program} {f : Func} {σ : Sym} {site n : Nat} {vers : List Nat}
  {q : Place} {j : Nat} {args : List Arg} {out : Out}

theorem lockShape (ok : withLock p f site n vers σ q j args = some out) :
    ∃ i l, StatsRefinement.recognize p i = some l ∧ out = locked l site n vers σ := by
  unfold withLock at ok
  split at ok <;> try contradiction
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨d,_,rest⟩ := ok
  split at rest <;> try contradiction
  simp only [Option.bind_eq_some_iff] at rest
  obtain ⟨l,recognition,_,_,rest⟩ := rest
  split at rest <;> try contradiction
  simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at rest
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,rfl⟩ := rest
  exact ⟨_,l,recognition,rfl⟩

#print axioms lockShape
end Makoto.S1.Raw.Full.ThreadQuestions
