import CoreVCMixedEntryReceipt

/-! Unbounded evaluation of the original scalar block. Preorder records
every invoked procedure, including each invocation in a nested callee.
There are no rank inputs, admission checks, contracts or evaluation
budgets in this relation. -/
namespace Makoto.S1.CoreVC.Native.FullTrace
open Bridge
open Entry (Event Answered)
open Calls (Site Answer readArgs)
open Calls.Mixed (dispatch decode iterate performOp)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

inductive Work where
  | block (f : Schema.Func) (code : List Schema.Stmt) (s : State)
  | instr (f : Schema.Func) (op : Calls.Mixed.Op) (s : State)

inductive Eval (p : Schema.Program) : Work → State → List Event → Prop where
  | empty {f : Schema.Func} {s : State} : Eval p (.block f [] s) s []
  | next {f : Schema.Func} {s u t : State} {op : Calls.Mixed.Op} {tail : List Schema.Stmt}
      {events more : List Event} {a : Schema.Stmt} :
      decode f a = some op →
      Eval p (.instr f op s) u events →
      Eval p (.block f tail u) t more →
      Eval p (.block f (a::tail) s) t (events ++ more)
  | store {f : Schema.Func} {e : Expr} {x : Int} {s : State} {i : Nat} {left right : Bool} {k : Scalar} :
      eval s none e = some x → k.fits x →
      Eval p (.instr f (.basic (.inl (.write i k e left right))) s) (Bridge.set s i x) []
  | test {f : Schema.Func} {s : State} {e : Expr} : eval s none e = some 1 →
      Eval p (.instr f (.basic (.inl (.check e))) s) s []
  | take {f : Schema.Func} {s t : State} {e : Expr} {x : Int} {yes no : List Schema.Stmt}
      {events : List Event} : eval s none e = some x → (x = 0 ∨ x = 1) →
      Eval p (.block f (if x = 1 then yes else no) s) t events →
      Eval p (.instr f (.basic (.inl (.branch e yes no))) s) t events
  | invoke {f g : Schema.Func} {s u : State} {args : List Int} {x : Int} {events : List Event}
      {c : Site} {b : Body} {k : Scalar} :
      readArgs f s c.args = some args →
      p.fns[c.target]? = some g → body g = some b →
      Eval p (.block g b.stmts (initial args)) u events →
      eval u none b.result = some x → slot f c.dst = some k → k.fits x →
      Eval p (.instr f (.basic (.inr c)) s) (Bridge.set s c.dst x)
        (⟨c.target,args,u,x⟩ :: events)
  | stop {f : Schema.Func} {s t : State} {events : List Event} {w : Loop.Cycle} :
      Eval p (.block f w.head s) t events → eval t none w.test = some 0 →
      Eval p (.instr f (.cycle w) s) t events
  | again {f : Schema.Func} {s t u v : State} {before inside after : List Event} {w : Loop.Cycle} :
      Eval p (.block f w.head s) u before → eval u none w.test = some 1 →
      Eval p (.block f w.body u) v inside →
      Eval p (.instr f (.cycle w) v) t after →
      Eval p (.instr f (.cycle w) s) t (before ++ inside ++ after)

variable {p : Schema.Program} {w : Work} {t v : State} {xs ys : List Event}

theorem unique (left : Eval p w t xs) (right : Eval p w v ys) : t = v ∧ xs = ys := by
  induction left generalizing v ys with
  | empty => cases right; exact ⟨rfl,rfl⟩
  | next dec _ _ head tail =>
    cases right with
    | next dec' one two =>
      cases Option.some.inj (dec.symm.trans dec')
      obtain ⟨rfl,rfl⟩ := head one
      obtain ⟨rfl,rfl⟩ := tail two
      exact ⟨rfl,rfl⟩
  | store got _ =>
    cases right with
    | store got' _ =>
      cases Option.some.inj (got.symm.trans got')
      exact ⟨rfl,rfl⟩
  | test => cases right; exact ⟨rfl,rfl⟩
  | take got _ _ ih =>
    cases right with
    | take got' _ path =>
      cases Option.some.inj (got.symm.trans got')
      exact ih path
  | invoke arg pos read _ result _ _ ih =>
    cases right with
    | invoke arg' pos' read' sub result' _ _ =>
      cases Option.some.inj (arg.symm.trans arg')
      cases Option.some.inj (pos.symm.trans pos')
      cases Option.some.inj (read.symm.trans read')
      obtain ⟨rfl,rfl⟩ := ih sub
      cases Option.some.inj (result.symm.trans result')
      exact ⟨rfl,rfl⟩
  | stop _ ok head =>
    cases right with
    | stop h _ => exact head h
    | again h bad _ _ =>
      obtain ⟨rfl,_⟩ := head h
      rw [ok] at bad
      contradiction
  | again _ ok _ _ head middle tail =>
    cases right with
    | stop h bad =>
      obtain ⟨rfl,_⟩ := head h
      rw [ok] at bad
      contradiction
    | again h _ b r =>
      obtain ⟨rfl,rfl⟩ := head h
      obtain ⟨rfl,rfl⟩ := middle b
      obtain ⟨rfl,rfl⟩ := tail r
      exact ⟨rfl,rfl⟩

def Good (p : Schema.Program) (w : Work) (t : State) : Prop :=
  ∃ es, Eval p w t es ∧ ∀ e ∈ es, Answered p e

theorem allEvents (ok : Good p w t) (u : State) (es : List Event) (ran : Eval p w u es) :
    t = u ∧ ∀ e ∈ es, Answered p e := by
  obtain ⟨_,one,good⟩ := ok
  obtain ⟨rfl,rfl⟩ := unique one ran
  exact ⟨rfl,good⟩

#print axioms unique
#print axioms allEvents
end Makoto.S1.CoreVC.Native.FullTrace
