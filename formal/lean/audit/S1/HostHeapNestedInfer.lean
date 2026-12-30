import HostHeapNestedArms

/-! Iterative invariant inference with a structural recursion limit
    separate from the fixed-point search limit. The final pass must
    check both nested blocks at the computed entry state. -/
namespace Makoto.S1.HostReserve.StaticBox.Lap.Nested
open Schema Raw Full HostLive HostBox
open Across (point put path Cost)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def attempt (p : Schema.Program) (f : Func) (visit : Scan) (l : Raw.Loop)
    (st : Static.St) : Option (Static.St × Static.St × Bound) := do
  let (test,a) ← visit st l.head
  let (.Bool,leave) ← Static.operand p f test l.cond | none
  let (back,b) ← visit leave l.body
  return (leave,back,loopCost a b)

def infer (p : Schema.Program) (f : Func) (visit : Scan) (l : Raw.Loop) :
    Nat → Static.St → Option (Static.St × Bound)
  | 0,_ => none
  | k+1,st => do
    let (leave,back,cost) ← attempt p f visit l st
    let joined ← Static.meet [st,back]
    if joined = st then return (leave,cost)
    else infer p f visit l k joined

variable {obs : Obs} {j : Job obs} {st u v : Static.St} {k m h : Spine Window}
    {s t r : Memory obs} {tick at' n d extra : Nat} {l : Raw.Loop}
    {a b : Bound} {xs ys rest : Block} {x : Window}
    {visit : Scan} {flag : Bool} {loc : Span}

theorem invariant (ok : infer j.p j.f visit l n st = some (u,a)) :
    ∃ start back, Static.Sub j.p j.f st start ∧
      attempt j.p j.f visit l start = some (u,back,a) ∧ Static.Sub j.p j.f back start := by
  induction n generalizing st with
  | zero => contradiction
  | succ n ih =>
    simp only [infer,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists] at ok
    obtain ⟨leave,back,cost,pass,joined,merge,rest⟩ := ok
    obtain ⟨_,one,sub⟩ := Static.met (p := j.p) (f := j.f) (xs := [st,back]) (x := st) (by simp)
    obtain ⟨_,two,post⟩ := Static.met (p := j.p) (f := j.f) (xs := [st,back]) (x := back) (by simp)
    cases Option.some.inj (merge.symm.trans one)
    cases Option.some.inj (merge.symm.trans two)
    split at rest
    · rename_i same
      cases Option.some.inj rest
      rw [same] at post
      exact ⟨st,back,.refl,pass,post⟩
    obtain ⟨start,endAt,next,good⟩ := ih rest
    exact ⟨start,endAt,sub.trans next,good⟩

theorem checkedLoop (sub : Sound j visit)
    (ok : infer j.p j.f visit l n st = some (u,a)) :
    Runs j st [instruction l flag loc] u a := by
  obtain ⟨start,back,pre,tested,post⟩ := invariant (j := j) ok
  simp only [attempt,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists] at tested
  obtain ⟨_,_,head,_,_,guard,pass⟩ := tested
  split at pass <;> try contradiction
  rename_i eq
  cases eq
  simp only [Option.bind_eq_some_iff,Prod.exists,Option.pure_def,Option.some.injEq,
    Prod.mk.injEq] at pass
  obtain ⟨_,_,body,rfl,rfl,rfl⟩ := pass
  exact loop pre (sub head) guard (sub body) post

#print axioms invariant
#print axioms checkedLoop
end Makoto.S1.HostReserve.StaticBox.Lap.Nested
