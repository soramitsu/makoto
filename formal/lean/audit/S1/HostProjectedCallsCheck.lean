import HostProjectedFlowAll
import HostHeapBorrowScan

/-! Check an explicit set of declarations, admitting recursion by
    verifying the call interface locally and every claimed body once.
    The depth of syntax search is independent of dynamic call depth. -/
namespace Makoto.S1.HostReserve.Projected.CallsFlow
open Schema Raw Full HostLive HostBox StaticBox
open StaticBox.Lap.Nested
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {st u v w inv back : Static.St}
    {op : StmtKind} {site tick depth n : Nat} {loc : Schema.Span} {post : Option Static.St}
    {xs ys code : Block} {cond : Schema.Operand} {l : Raw.Loop}
variable {g root : Func} {ids : List Nat} {i j : Nat} {dst : Option Nat} {args : List Arg}
    {ghosts : List Spec} {x y : Window} {k : Spine Window}

def localStep (p : Schema.Program) (ids : List Nat) (f : Func) (st : Static.St)
    (op : StmtKind) : Option Static.St :=
  match advance p f st op with
  | some v => some v
  | none => Reentrant.user p f ids st op

def check (p : Schema.Program) (ids : List Nat) (f : Func) : Nat → Flow.Visit
  | _,st,[] => some (some st)
  | 0,_,_::_ => none
  | d+1,st,x::tail => do
    let visit := check p ids f d
    match x.kind with
    | .If c yes no =>
      guard (Calls.gentle f x.kind)
      let mid ← Flow.test p f st c
      let left ← Flow.continues visit mid yes
      let right ← Flow.continues visit mid no
      visit (Static.merge left right) tail
    | .While head c _ _ body _ =>
      let loop ← Static.settle (Flow.round p f visit head c body) (Static.patience f) st
      let leave ← loop.leave.head?
      visit leave tail
    | .Return _ =>
      guard (tail.isEmpty && Across.exit p f st x.kind)
      return none
    | k => visit (← localStep p ids f st k) tail

def Code (p : Schema.Program) (ids : List Nat) (f : Func)
    (st : Static.St) (code : Block) (post : Option Static.St) :=
  ∃ depth, check p ids f depth st code = some post

def inspect (p : Schema.Program) (ids : List Nat) (depth i : Nat) : Option Func := do
  let f ← p.fns[i]?
  let code ← f.body
  guard (Calls.declared p f)
  let .none ← check p ids f depth (Static.begin f) code | none
  return f

def closed (p : Schema.Program) (ids : List Nat) (depth : Nat) :=
  ids.all fun i => (inspect p ids depth i).isSome

def Family (p : Schema.Program) (ids : List Nat) : Prop :=
  ∀ i ∈ ids, ∀ f, p.fns[i]? = some f → Calls.declared p f = true ∧
    ∃ code, f.body = some code ∧ Code p ids f (Static.begin f) code none

theorem member (ok : inspect p ids depth i = some f) :
    p.fns[i]? = some f ∧ Calls.declared p f = true ∧
    ∃ code, f.body = some code ∧ Code p ids f (Static.begin f) code none := by
  simp only [inspect,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded] at ok
  obtain ⟨_,fn,code,body,_,decl,_,pass,ok⟩ := ok
  split at ok <;> try contradiction
  cases ok
  exact ⟨fn,decl,code,body,depth,pass⟩

theorem family (ok : closed p ids depth = true) : Family p ids := by
  intro i mem f fn
  obtain ⟨_,pass⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp ok i mem)
  obtain ⟨eq,good⟩ := member pass
  rw [fn] at eq
  cases eq
  exact good

#print axioms member
#print axioms family
end Makoto.S1.HostReserve.Projected.CallsFlow
