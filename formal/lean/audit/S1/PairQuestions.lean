import StatsCounterAssertion

/-! Questions for a pair of ordered unsigned counters. The functions
    are selected by their decoded declarations and bodies. Every
    refinement has its own transcript label. A write must establish
    the invariant before it is available to the next statement. -/
namespace Makoto.S1.Raw.Full.PairQuestions
open Schema Goal StatsRefinement
open Goal.Package
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

structure Row where
  refined : Bool
  goal : Obligation

def ordinary (g : Obligation) : Row := ⟨false,g⟩
def demand (σ : Sym) (site : Nat) (l : Layout) (v : Term) : Row :=
  ⟨true,σ.raise site .assertion (invariant l v)⟩

def constructor (p : Program) (f : Func) : Option (List Row) := do
  let qs ← StatsConstructor.goals p f
  return qs.map fun q => ⟨decide (q.kind = .refinement),q.goal⟩

def plain (f : Func) : Bool :=
  f.ret == .Unit && !f.mayDiverge && f.decreases.isEmpty && f.effects.isEmpty &&
  f.contractCases.isEmpty && f.traitContract.isNone && f.intrinsic.isNone

def smaller (a b : Term) : Term := .ite (a.le b) a b

def post (l : Layout) (old current x y : Term) : List Term :=
  let first := Term.field l.base 0 current
  let second := Term.field l.base 1 current
  let plus := fun j t => Term.bin .add (.field l.base j old) t
  [invariant l current,first.eq (smaller (plus 0 x) (.int (maximum l))),
    invariant l current,second.eq (smaller (plus 1 y) first)]

def seed (l : Layout) (f : Func) : Sym :=
  let st : Var := ⟨0,.Struct l.base,.version 0 0⟩
  let a : Var := ⟨1,.Int l.word,.version 1 0⟩
  let b : Var := ⟨2,.Int l.word,.version 2 0⟩
  let v := Term.var st.name
  ⟨[st,a,b],[StatsRefinement.condition l v,(Term.var a.name).range l.word,
    (Term.var b.name).range l.word,invariant l v],
    [some v,some (.var a.name),some (.var b.name)] ++ List.replicate (f.locals.length-3) none⟩

def write (p : Program) (l : Layout) (f : Func) (σ : Sym) (n : Nat) (vers : List Nat)
    (s : Stmt) : Option (Sym × List Nat × Row) := do
  let .Assign ⟨0,[.Field j]⟩ (.Copy src) := s.kind | none
  guard (j < 2 ∧ tyOf f (.Copy src) = some (.Int l.word))
  let value := Term.update l.base j (← σ.at 0) (← σ.at src)
  let k ← vers[0]?
  let x : Var := ⟨n,.Struct l.base,.version 0 k⟩
  let v := Term.var x.name
  let next : Sym := ⟨σ.binders ++ [x],σ.facts ++ [v.eq value],σ.cur.set 0 (some v)⟩
  guard (value.low n && (Goal.condition p (.Struct l.base) v).isSome)
  return (next.assume (StatsRefinement.condition l v),vers.set 0 (k+1),demand next s.site l v)

def record (p : Program) (l : Layout) (i : Nat) (f : Func) (code : List Stmt) :
    Option (List Row) := do
  guard (Counter.declared l i f)
  let [a,b,⟨.Return none,site,_⟩] := code.drop (code.length-3) | none
  let front := code.take (code.length-3)
  guard ((modifiesAll front).all fun x => decide (3 ≤ x))
  let d ← f.locals[0]?
  let base := {f with locals := f.locals.set 0 {d with ty := .Struct l.base}}
  let σ := seed l f
  let out ← Goal.block p base σ.cur front 3 ([1,1,1] ++ List.replicate (f.locals.length-3) 0) σ
  guard (out.exits.isEmpty && out.goals.all fun g => g.cls == .overflow)
  let τ ← out.next
  let (u,vers,r) ← write p l base τ (3+out.used) out.vers a
  let (v,_,s) ← write p l base u (4+out.used) vers b
  let now ← v.at 0
  let more := post l (← σ.at 0) now (← σ.at 1) (← σ.at 2)
  return out.goals.map ordinary ++ [r,s,demand v site l now] ++
    more.tail.map fun t => ordinary (v.raise site .postcondition t)

def sameArg : Operand → Operand → Bool
  | .Copy a,.Copy b => a == b
  | .Const (.Int a t),.Const (.Int b u) => a == b && t == u
  | _,_ => false

def update (p : Program) (l : Layout) (i k n version : Nat) (σ : Sym) (s : Stmt)
    (a b : Schema.Operand) : Option (Sym × Row) := do
  let .Call none (.Fn j) [.Mut ⟨slot,[]⟩,.Value x,.Value y] [] := s.kind | none
  guard (slot == k && sameArg x a && sameArg y b)
  guard (Counter.declared l i (← p.fns[j]?))
  let old ← σ.at k
  let lhs ← Goal.operand σ a
  let rhs ← Goal.operand σ b
  let reply : Var := ⟨n,.Struct l.base,.final s.site 0⟩
  let copy : Var := ⟨n+1,.Struct l.base,.version k version⟩
  let r := Term.var reply.name
  let v := Term.var copy.name
  let learned := StatsRefinement.condition l r :: post l old r lhs rhs ++ [v.eq r]
  return (⟨σ.binders ++ [reply,copy],σ.facts ++ learned,σ.cur.set k (some v)⟩,demand σ s.site l old)

def forwarding (p : Program) (l : Layout) (i : Nat) (f : Func) (code : List Stmt) :
    Option (List Row) := do
  let [⟨0,.RefMut⟩,⟨1,.Ref⟩,⟨2,.Ref⟩] := f.params | none
  guard (f.locals.map (·.ty) = [.Refined i,.Int l.word,.Int l.word])
  let [⟨pre,.Refinement,_⟩] := f.requires | none
  let [⟨after,.Refinement,_⟩] := f.ensures | none
  guard (Counter.invariant l i pre && Counter.invariant l i after)
  let [s,⟨.Return none,site,_⟩] := code | none
  let (σ,r) ← update p l i 0 3 1 (seed l f) s (.Copy 1) (.Copy 2)
  return [r,demand σ site l (← σ.at 0)]

def equal (l : Layout) (v : Term) (x y : Int) : Term :=
  .and (.eq (.field l.base 0 v) (.int x)) (.eq (.field l.base 1 v) (.int y))

def sweep (p : Program) (l : Layout) (i : Nat) : Nat → Nat → Sym → List Stmt → Option (List Row)
  | _,_,_,[⟨.Return none,_,_⟩] => some []
  | n,m,σ,s::⟨.Ghost (.Assert prop .Auto),site,_⟩::ss => do
    let .Call _ _ [_,.Value (.Const (.Int a t)),.Value (.Const (.Int b u))] _ := s.kind | none
    guard (t = l.word ∧ u = l.word)
    let _ ← StatsConstructor.literal t a
    let _ ← StatsConstructor.literal u b
    let (τ,r) ← update p l i 1 n m σ s (.Const (.Int a t)) (.Const (.Int b u))
    let (x,y) ← Counter.assertion l i 1 prop
    let t := equal l (← τ.at 1) x y
    return r :: ordinary (τ.raise site .assertion t) :: (← sweep p l i (n+2) (m+1) (τ.assume t) ss)
  | _,_,_,_ => none

def consumer (p : Program) (l : Layout) (i : Nat) (f : Func) (code : List Stmt) :
    Option (List Row) := do
  guard (f.params.isEmpty && f.requires.isEmpty && f.ensures.isEmpty &&
    decide (f.locals.map (·.ty) = [.Refined i,.Refined i]))
  let ⟨.Call (some 0) (.Fn j) [] [],site,_⟩ :: ⟨.Let 1 (.Use (.Move 0)),_,_⟩ :: ss := code | none
  let c ← StatsConstructor.plan p (← p.fns[j]?)
  guard (c.refined = i ∧ c.layout = l ∧ 2 < ss.length)
  let reply : Var := ⟨0,.Struct l.base,.reply site⟩
  let dest : Var := ⟨1,.Struct l.base,.version 0 0⟩
  let moved : Var := ⟨2,.Struct l.base,.version 1 0⟩
  let r := Term.var reply.name
  let d := Term.var dest.name
  let v := Term.var moved.name
  let facts := [StatsRefinement.condition l r,invariant l r,equal l r c.expectedFirst c.expectedSecond,
    d.eq r,v.eq d,StatsRefinement.condition l v]
  sweep p l i 3 1 ⟨[reply,dest,moved],facts,[none,some v]⟩ ss

def counters (p : Program) (f : Func) : Option (List Row) := do
  guard (plain f && f.locals.all fun d => !d.ghost)
  let .Refined i := (← f.locals[0]?).ty | none
  let l ← recognize p i
  let code ← f.body
  if f.params.isEmpty then consumer p l i f code
  else if (f.params[1]?).any (fun q => q.mode == .Ref) then forwarding p l i f code
  else record p l i f code

def goals (p : Program) (f : Func) : Option (List Row) := do
  let rows ← constructor p f <|> counters p f
  guard (rows.all fun r => r.goal.closed p)
  return rows.mergeSort fun a b => a.goal.before b.goal

end Makoto.S1.Raw.Full.PairQuestions
