import LoanMachine

/-! Total correctness for every finite execution prefix, independent of the
orders chosen for the borrower calls. The length counts scalar transitions.
Each pop includes a terminating execution of a borrowed routine. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint
open CoreVC.Native
set_option autoImplicit false
set_option maxHeartbeats 4000000

def initial (a : Machine.Config) (root : Active) : Config := ⟨a,root,[]⟩

def last (root : Active) (t : Bridge.State) (u : Frame) : Config :=
  ⟨⟨[],t⟩,⟨⟨root.id,u⟩,[]⟩⟩

structure Total (p : Schema.Program) (d : Sequence.Env) (r : Route)
    (allow : Nat → Prop) (root : Active) (f : Proc) (a : Machine.Config) (t : Bridge.State)
    (n : Nat) (u : Frame) : Prop where
  scalar : Machine.Finishes p t a n
  complete : Prefix p d r (initial a root) n (last root t u)
  restored : Starts d.toWorld f u ∧ Returns f.formals root.frame u
  progress : ∀ m z, Prefix p d r (initial a root) m z →
    Machine.Prefix p a m z.scalar ∧ Aligned d r allow root z ∧
    ((m = n ∧ z = last root t u ∧ ∀ o, step p d r o z = none) ∨
      (m < n ∧ ∃ l b, Edge p d r z l b))
  deterministic : ∀ m z b, Prefix p d r (initial a root) m z →
    Prefix p d r (initial a root) m b → z = b

variable {p : Schema.Program} {d : Sequence.Env} {r : Route} {allow : Nat → Prop}
  {root : Active} {f : Proc} {t : Bridge.State} {u : Frame} {a : Machine.Config}
  {m n : Nat} {c b : Config} {o : Choice} {l : Machine.Label}

theorem total (all : Sequence.Entire d) (fit : Compatible p d r allow)
    (admitted : allow root.id) (target : d.lookup root.id = some f)
    (start : Starts d.toWorld f root.frame) (empty : pendingCalls a.stack = [])
    (scalar : Machine.Finishes p t a n) : ∃ u, Total p d r allow root f a t n u := by
  have safe : Safe d r allow root (pendingCalls a.stack) ⟨root,[]⟩ := by
    rw [empty]
    exact .base admitted target start start (identity _ _)
  obtain ⟨u,h⟩ := lift all fit scalar safe
  have path : Prefix p d r (initial a root) n (last root t u) := by
    simpa [initial,last] using h.reachable (.nil (c := initial a root))
  refine ⟨u,scalar,path,?_,?_,fun _ _ _ => h.agree⟩
  · obtain ⟨k,eq,fin⟩ := h.consume path
    have zero : k = 0 := by omega
    subst k
    cases fin with
    | done final =>
      cases final with
      | base _ look _ ready kept =>
        cases look.symm.trans target
        exact ⟨ready,kept⟩
  · intro m z seen
    refine ⟨seen.project,?_⟩
    obtain ⟨_,eq,fin⟩ := h.consume seen
    cases fin with
    | done final => exact ⟨final,.inl ⟨eq.symm,rfl,fun _ => rfl⟩⟩
    | next aligned edge _ => exact ⟨aligned,.inr ⟨by omega,_,_,edge⟩⟩

theorem Total.every (h : Total p d r allow root f a t n u)
    (path : Prefix p d r (initial a root) m c) (perm : Allowed o)
    (st : step p d r o c = some (l,b)) : Edge p d r c l b := by
  rcases (h.progress _ _ path).2.2 with ⟨_,_,stop⟩ | ⟨_,_,_,verified⟩
  · rw [stop] at st
    contradiction
  obtain ⟨_,_⟩ := Prod.mk.inj (Option.some.inj (st.symm.trans (verified.orders _ perm)))
  subst_vars
  exact verified

theorem Total.terminal (h : Total p d r allow root f a t n u)
    (path : Prefix p d r (initial a root) m c) (perm : Allowed o)
    (st : step p d r o c = none) : m = n ∧ c = last root t u := by
  rcases (h.progress _ _ path).2.2 with ⟨eq,result,_⟩ | ⟨_,_,_,verified⟩
  · exact ⟨eq,result⟩
  rw [verified.orders _ perm] at st
  contradiction

theorem Total.bounded (h : Total p d r allow root f a t n u) :
    ¬ ∀ m, ∃ z, Prefix p d r (initial a root) m z := by
  intro inf
  obtain ⟨_,path⟩ := inf (n+1)
  rcases (h.progress _ _ path).2.2 with ⟨eq,_,_⟩ | ⟨lt,_⟩ <;> omega

def Runs (p : Schema.Program) (d : Sequence.Env) (r : Route) (allow : Nat → Prop)
    (root : Active) (f : Proc) (a : Machine.Config) (t : Bridge.State) :=
  ∃ n u, Total p d r allow root f a t n u

def EntryTotal (p : Schema.Program) (d : Sequence.Env) (r : Route)
    (allow : Nat → Prop) (root : Active) (f : Proc) :=
  ∃ i g raw t, p.entry = some i ∧ p.fns[i]? = some g ∧ g.body = some raw ∧
    MixedEntry.UnitReturn raw ∧ CoreVC.Frame g t ∧
    Runs p d r allow root f ⟨[.block g raw.dropLast],Bridge.initial []⟩ t

theorem main (all : Sequence.Entire d) (fit : Compatible p d r allow)
    (admitted : allow root.id) (target : d.lookup root.id = some f)
    (start : Starts d.toWorld f root.frame) (h : FullTrace.Complete p) :
    EntryTotal p d r allow root f := by
  obtain ⟨_,i,g,raw,t,es,pos,found,code,ret,typed,good,run⟩ := h
  obtain ⟨n,fin⟩ := Machine.resume ((run t es).mpr ⟨rfl,rfl⟩) good [] ⟨0,.halted⟩
  exact ⟨i,g,raw,t,pos,found,code,ret,typed,n,total all fit admitted target start rfl fin⟩

theorem procedure (all : Sequence.Entire d) (fit : Compatible p d r allow)
    (admitted : allow root.id) (target : d.lookup root.id = some f)
    (start : Starts d.toWorld f root.frame) (h : FullTrace.Complete p)
    {g : Schema.Func} {body : CoreVC.Body} {i : Nat} {args : List Int}
    (idx : 5 ≤ i) (other : p.entry ≠ some i) (pos : p.fns[i]? = some g)
    (read : CoreVC.body g = some body) (adm : CoreVC.Admitted g body args) :
    ∃ t x, CoreVC.Calls.Answer g body args t x ∧
      Runs p d r allow root f ⟨[.block g body.stmts],Bridge.initial args⟩ t := by
  obtain ⟨t,x,es,ans,good,ran⟩ := FullTrace.procedure h.1 idx other pos read adm
  obtain ⟨n,fin⟩ := Machine.resume ((ran t es).mpr ⟨rfl,rfl⟩) good [] ⟨0,.halted⟩
  exact ⟨t,x,ans,n,total all fit admitted target start rfl fin⟩

#print axioms total
#print axioms Total.every
#print axioms Total.terminal
#print axioms Total.bounded
#print axioms main
#print axioms procedure
end Makoto.S1.Loans.Nested.Borrow.Joint
