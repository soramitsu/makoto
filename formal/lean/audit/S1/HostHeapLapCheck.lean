import HostHeapForkCheck

/-! Close the ordinary-call and box scanner under a loop back edge.
    Each pass checks every branch and every direct callee in the head
    and body. Search exhaustion is a refusal. The separate execution
    bound limits how many visits to the header are guaranteed. -/
namespace Makoto.S1.HostReserve.StaticBox.Lap
open Schema Raw Full HostLive HostBox
open Across (point put path Cost)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

structure Plan where
  start : Static.St
  test : Static.St
  leave : Static.St
  back : Static.St
  head : Cost
  body : Cost

def inspect (p : Schema.Program) (f : Func) (l : Raw.Loop) (depth : Nat)
    (st : Static.St) : Option Plan := do
  let (test,a) ← Fork.scan p depth f st l.head
  let (.Bool,u) ← Static.operand p f test l.cond | none
  let (back,b) ← Fork.scan p depth f u l.body
  return ⟨st,test,u,back,a,b⟩

def settle (p : Schema.Program) (f : Func) (l : Raw.Loop) (depth : Nat) :
    Nat → Static.St → Option Plan
  | 0,_ => none
  | k+1,st => do
    let a ← inspect p f l depth st
    let joined ← Static.meet [st,a.back]
    if joined = st then return a
    else settle p f l depth k joined

structure Checked (p : Schema.Program) (f : Func) (l : Raw.Loop) (a : Plan) : Prop where
  head : Fork.Runs p f a.start l.head a.test a.head
  test : Static.operand p f a.test l.cond = some (.Bool,a.leave)
  body : Fork.Runs p f a.leave l.body a.back a.body
  headDraws : a.head.draws ≤ a.head.ticks
  bodyDraws : a.body.draws ≤ a.body.ticks

variable {p : Schema.Program} {f : Func} {l : Raw.Loop} {depth patience : Nat}
    {st : Static.St} {a : Plan}

theorem inspected (ok : inspect p f l depth st = some a) :
    st = a.start ∧ Checked p f l a := by
  simp only [inspect,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists] at ok
  obtain ⟨_,_,one,_,_,test,ok⟩ := ok
  split at ok <;> try contradiction
  rename_i eq
  cases eq
  simp only [Option.bind_eq_some_iff,Prod.exists,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,_,two,rfl⟩ := ok
  obtain ⟨head,first⟩ := Fork.scanned p depth one
  obtain ⟨body,second⟩ := Fork.scanned p depth two
  exact ⟨rfl,head,test,body,first,second⟩

theorem settled (ok : settle p f l depth patience st = some a) :
    Static.Sub p f st a.start ∧ Checked p f l a ∧ Static.Sub p f a.back a.start := by
  induction patience generalizing st with
  | zero => contradiction
  | succ n ih =>
    simp only [settle,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨v,pass,joined,merge,rest⟩ := ok
    obtain ⟨_,one,sub⟩ := Static.met (p := p) (f := f) (xs := [st,v.back]) (x := st) (by simp)
    obtain ⟨_,two,back⟩ := Static.met (p := p) (f := f) (xs := [st,v.back]) (x := v.back) (by simp)
    cases Option.some.inj (merge.symm.trans one)
    cases Option.some.inj (merge.symm.trans two)
    split at rest
    · rename_i same
      cases Option.some.inj rest
      obtain ⟨eq,checked⟩ := inspected pass
      rw [same,eq] at back
      exact ⟨by rw [eq];exact .refl,checked,back⟩
    obtain ⟨next,good⟩ := ih rest
    exact ⟨sub.trans next,good⟩

#print axioms inspected
#print axioms settled
end Makoto.S1.HostReserve.StaticBox.Lap
