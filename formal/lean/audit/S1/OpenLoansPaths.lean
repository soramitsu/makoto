import MutRelease

/-! The prefix before a call is operational. It mentions neither
symbolic environments nor satisfied proof annotations. Every completed
loop round and skipped sibling in the prefix is a genuine S1 run. -/
namespace Makoto.S1.Mutable.OpenLoans
open Bridge Emit Owned
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

structure Site where
  site : Nat
  dst : Option Nat
  callee : Nat
  args : List Actual
  deriving DecidableEq

def Site.step (u : Site) := Step.call u.site u.dst u.callee u.args

def Runs (ds : Table) (id : Nat) (f : Fn) (cmd : Cmd) (s t : State) (x : Flow Int) :=
  ∃ g, Run (program ds) (execute id f cmd) s t x g

def round (id : Nat) (f : Fn) (site : Nat) (h : Cmd) (q : Arg) (b : Cmd) :=
  Code.seq (execute id f h) (choose id site f.base q (execute id f b) (.brk 0))

inductive Rounds (ds : Table) (id : Nat) (f : Fn) (site : Nat) (h : Cmd)
    (q : Arg) (b : Cmd) (s : State) : State → Prop where
  | start : Rounds ds id f site h q b s s
  | snoc {t u x g} : Rounds ds id f site h q b s t →
      Run (program ds) (round id f site h q b) t u x g → back x = true →
      Rounds ds id f site h q b s u

/-- One descent into an immediate child of the current command.
Re-entering a loop head skips any finite number of back edges. -/
inductive Child (ds : Table) (id : Nat) (f : Fn) : Cmd → State → Cmd → State → Prop where
  | first {a b s} : Child ds id f (.seq a b) s a s
  | second {a b s t} : Runs ds id f a s t .next → Child ds id f (.seq a b) s b t
  | yes {site q a b s} : read s q = 1 → Child ds id f (.branch site q a b) s a s
  | no {site q a b s} : read s q ≠ 1 → Child ds id f (.branch site q a b) s b s
  | head {site h q qs rank b s t} : Rounds ds id f site h q b s t →
      Child ds id f (.loop site h q qs rank b) s h t
  | body {site h q qs rank b s t u} : Rounds ds id f site h q b s t →
      Runs ds id f h t u .next → read u q = 1 →
      Child ds id f (.loop site h q qs rank b) s b u

inductive WithinBody (ds : Table) (id : Nat) (f : Fn) (c : Site) (t : State) :
    Cmd → State → Prop where
  | here : WithinBody ds id f c t (.atom c.step) t
  | under {a b s u} : Child ds id f a s b u → WithinBody ds id f c t b u →
      WithinBody ds id f c t a s

def At (ds : Table) (id : Nat) (f : Fn) (old : State) (c : Site) (s : State) :=
  WithinBody ds id f c s f.body old

variable {ds : Table} {id : Nat} {f : Fn} {cmd : Cmd} {s t : State} {c : Site}

theorem member (h : WithinBody ds id f c t cmd s) : c.step ∈ cmd.atoms := by
  induction h with
  | here => exact List.mem_cons_self
  | under edge _ ih =>
    cases edge with
    | first | yes | head => exact List.mem_append_left _ ih
    | second | no | body => exact List.mem_append_right _ ih

/-- A nested invocation is reached from an admitted root through
actual calls. There is no precondition on any intermediate callee. -/
inductive Stack (ds : Table) (root : Nat) (input : State) : Nat → State → Prop where
  | start : Stack ds root input root input
  | push {i old f c s} : Stack ds root input i old → ds[i]? = some (.proc f) →
      At ds i f old c s → Stack ds root input c.callee (incoming c.args s)

def Live (ds : Table) (i : Nat) (f : Fn) (old : State) (a : Cmd) (s : State) :=
  ∃ entry k p r ρ, run ds i f entry a k p = some r ∧ Proved r.supply ∧
    Extended.FitsStack k p.path ∧ Context f old entry p s ρ

theorem begin {inv : Inventory} (matchesTable : Matches ds inv) (goals : Valid inv.goals)
    (atFn : ds[id]? = some (.proc f)) (adm : pre f.base s) :
    Live ds id f s f.body s := by
  obtain ⟨arity,params,p,reqs,w,init,compiled,done,ok⟩ :=
    procedure_goals matchesTable goals atFn
  obtain ⟨typed,scope,ρ,real⟩ := Total.initialize_path params adm init compiled
  have frame : Frame f s s := by
    refine ⟨?_,?_,fun _ _ _ => rfl,typed⟩
    · intro i x assigned
      obtain ⟨xs,rfl,_,all,_⟩ := adm
      exact all _ (List.mem_of_getElem? (show xs[i]? = some x from assigned))
    · intro i hi
      obtain ⟨xs,rfl,len,_,_⟩ := adm
      have lt : i < xs.length := by omega
      simp [initial,List.getElem?_eq_getElem lt]
  have vars := typed.actual real
  simp only [compile,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at done
  obtain ⟨r,steps,_,_,rfl⟩ := done
  exact ⟨_,_,_,_,ρ,steps,ok,by simp [Extended.FitsStack],frame,scope,real,
    vars,scope.2⟩

#print axioms member
#print axioms begin
end Makoto.S1.Mutable.OpenLoans
