import LoanLoopsTags

/-! Read actual loop clauses and retain source sites and guard slots.
The original scalar clause reader independently checks the full list. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.LoopCheck
open Control Steps Contracts
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

structure Entry where
  slot : Nat
  site : Nat
  assertion : Schema.Clause
  rank : Schema.Spec

def Entry.stated (d : Entry) := expected d.slot d.site

inductive Form where
  | plain
  | branch (left right : Raw)
  | loop (entry : Entry) (body : Raw)
  | reject

def form (s : Schema.Stmt) : Form :=
  match s.kind with
  | .If _ a b => .branch a b
  | .While _ (.Copy j) [inv] [dec] body false => .loop ⟨j,s.site,inv,dec⟩ body
  | .While .. => .reject
  | _ => .plain

def collect : Nat → Raw → Option (List Entry)
  | 0,_ => none
  | _+1,[] => some []
  | n+1,x :: xs => do
    let tail ← collect n xs
    match form x with
    | .plain => return tail
    | .reject => none
    | .loop d b => return d :: ((← collect n b) ++ tail)
    | .branch a b => return (← collect n a) ++ (← collect n b) ++ tail

inductive Located (d : Entry) : Raw → Prop
  | here {x : Schema.Stmt} {xs b : Raw} : form x = .loop d b → Located d (x :: xs)
  | rest {x : Schema.Stmt} {xs : Raw} : Located d xs → Located d (x :: xs)
  | nested {x : Schema.Stmt} {xs b : Raw} {outer : Entry} :
      form x = .loop outer b → Located d b → Located d (x :: xs)
  | left {x : Schema.Stmt} {xs a b : Raw} :
      form x = .branch a b → Located d a → Located d (x :: xs)
  | right {x : Schema.Stmt} {xs a b : Raw} :
      form x = .branch a b → Located d b → Located d (x :: xs)

theorem location {n : Nat} {body : Raw} {items : List Entry} {d : Entry}
    (ok : collect n body = some items) (mem : d ∈ items) : Located d body := by
  induction n generalizing body items with
  | zero => contradiction
  | succ n ih =>
    cases body with
    | nil =>
      cases Option.some.inj ok
      contradiction
    | cons x xs =>
      cases view : form x <;>
        simp only [collect,view,bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at ok
      · obtain ⟨_,found,rfl⟩ := ok
        exact .rest (ih found mem)
      · obtain ⟨_,tail,_,a,_,b,rfl⟩ := ok
        rcases List.mem_append.mp mem with left|right
        · rcases List.mem_append.mp left with first|second
          · exact .left view (ih a first)
          · exact .right view (ih b second)
        · exact .rest (ih tail right)
      · obtain ⟨_,tail,_,b,rfl⟩ := ok
        rcases List.mem_cons.mp mem with same|other
        · subst d
          exact .here view
        · rcases List.mem_append.mp other with first|second
          · exact .nested view (ih b first)
          · exact .rest (ih tail second)
      · simp at ok

def rankRead (f : Schema.Func) (term : Schema.Spec) : Option CoreVC.Expr := do
  let (.math,e) ← CoreVC.formula f false false 128 term | none
  return e

def writtenAs (f : Schema.Func) (d : Entry) : Bool :=
  (d.assertion.origin == .Inline || d.assertion.origin == .SpecFile) &&
  decide (CoreVC.prop f false false d.assertion.prop = some d.stated.invariant ∧
    rankRead f d.rank = some d.stated.decreases)

def aligned (f : Schema.Func) (body : Raw) (a : Recognize.Shape) (ds : List Entry) : Bool :=
  ds.all (writtenAs f) && decide (
    (ds.map Entry.site).Nodup ∧ (ds.map Entry.slot).Nodup ∧
    ds.map Entry.slot = tags (counter a.term) ∧
    annotations f (a.fuel + 1) body = some (ds.map Entry.stated))

def inspect (p : Schema.Program) (a : Recognize.Shape) : Option (List Entry) := do
  let f ← p.fns[9]?
  let body ← f.body
  let ds ← collect (a.fuel + 1) body
  if aligned f body a ds then some ds else none

structure Source (p : Schema.Program) (a : Recognize.Shape) (ds : List Entry)
    (f : Schema.Func) (body : Raw) : Prop where
  fn : p.fns[9]? = some f
  code : f.body = some body
  names : collect (a.fuel + 1) body = some ds
  origins : ∀ d ∈ ds, writtenAs f d = true
  sites : (ds.map Entry.site).Nodup
  guards : (ds.map Entry.slot).Nodup
  binders : ds.map Entry.slot = tags (counter a.term)
  declared : annotations f (a.fuel + 1) body = some (ds.map Entry.stated)

theorem source {p : Schema.Program} {a : Recognize.Shape} {ds : List Entry}
    (ok : inspect p a = some ds) : ∃ f body, Source p a ds f body := by
  simp only [inspect,bind,Option.bind_eq_some_iff] at ok
  obtain ⟨f,fn,b,body,ds',ls,ok⟩ := ok
  split at ok
  next h =>
    cases Option.some.inj ok
    simp only [aligned,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
    exact ⟨f,b,fn,body,ls,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩
  next => contradiction

theorem expanded {f : Schema.Func} {d : Entry} (ok : writtenAs f d = true) :
    CoreVC.prop f false false d.assertion.prop = some d.stated.invariant ∧
    CoreVC.formula f false false 128 d.rank = some (.math,d.stated.decreases) := by
  simp only [writtenAs,Bool.and_eq_true,decide_eq_true_eq] at ok
  have h := ok.2
  refine ⟨h.1,?_⟩
  have read := h.2
  unfold rankRead at read
  cases found : CoreVC.formula f false false 128 d.rank with
  | none => rw [found] at read; contradiction
  | some pair =>
    rw [found] at read
    rcases pair with ⟨k,e⟩
    cases k <;> first | contradiction | exact congrArg (fun e => some (_,e)) (Option.some.inj read)

#print axioms location
#print axioms source
#print axioms expanded
end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.LoopCheck
