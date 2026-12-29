import HostReserveEngine
import HostBoxRun
import HostStackReturn

/-! Lift the local fallible-box check to the mixed engine with suspended
    callers. The live frame retains ticket typing and the slice lengths
    needed by a waiting caller, on both oracle outcomes. -/
namespace Makoto.S1.HostReserve.StaticBox
open Schema Raw Full HostLive HostBox
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {obs : Obs} {p : Schema.Program} {f : Func} {s : Memory obs} {l i : Nat}
    {o : Schema.Operand} {st z : Static.St} {a : Nat} {ids : List Nat}

def call (l i : Nat) (o : Schema.Operand) : StmtKind :=
  .Call (some l) (.Fn i) [.Value o] []

private theorem dispatch {ty : Schema.Ty} (ok : BoxOracle.inputType p f i = some ty) :
    HostReserve.marked p (call l i o) = false ∧ HostBox.marked p (call l i o) = true := by
  simp only [BoxOracle.inputType,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨g,idx,ok⟩ := ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  simp only [Option.bind_eq_some_iff,Calls.guarded] at ok
  have op : Calls.opOf g = some .BoxTryNew := ok.choose_spec.1.1
  simp only [call,HostReserve.marked,HostBox.marked,idx,Option.bind_some]
  unfold Calls.opOf at op
  split at op <;> try contradiction
  cases op
  simp_all

private theorem stable {oracle : Oracle} {r t : BoxOracle.State}
    (well : TicketTypes f r.store) (ok : BoxOracle.check p f st l i o = some z)
    (run : BoxOracle.install oracle r l o = some t) :
    TicketTypes f t.store ∧ Calls.Fixed p f r.store t.store := by
  simp only [BoxOracle.check,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Prod.exists] at ok
  obtain ⟨_,_,_,_,_,_,_,binding⟩ := ok
  obtain ⟨_,_,bound⟩ := Calls.delivered binding
  simp only [BoxOracle.install,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Prod.exists,BoxOracle.delivered] at run
  obtain ⟨x,m,read,_,u,drew,_,stored,rfl⟩ := run
  have data : m.locals = u.store.locals ∧ m.tickets = u.store.tickets := by
    cases choice : oracle r.next <;> cases stock : r.stock <;>
      simp [BoxOracle.draw,Heap.run,choice,stock] at drew
    all_goals obtain ⟨_,rfl⟩ := drew; exact ⟨rfl,rfl⟩
  have tickets : TicketTypes f u.store := by
    unfold TicketTypes
    rw [← data.2]
    exact well.read read
  refine ⟨tickets.assigned stored,?_⟩
  intro j d found sliced
  have ne : l ≠ j := by
    intro eq
    subst j
    rw [Calls.boundFlat bound found] at sliced
    contradiction
  have mid : Calls.Stays j m u.store := by
    intro v loc
    exact .inr ⟨v,by rw [data.1]; exact loc,rfl,rfl⟩
  exact (Calls.operandStays read).trans (mid.trans (Calls.assignStays (fun eq => absurd eq ne) stored))

theorem progress (closed : Static.Closed p f)
    (live : StaticSite.Frame p f (Calls.viewsOf f) st s.host.calls)
    (stock : s.stock = a::ids) (ok : BoxOracle.check p f st l i o = some z)
    (quiet : Calls.gentle f (call l i o) = true) (oracle : Oracle) :
    ∃ t, HostReserve.perform oracle p s (call l i o) = .ok {data := commit s t} ∧
      StaticSite.Frame p f (Calls.viewsOf f) z (Machine.put s.host.calls t.store) ∧
      Calls.Fixed p f s.host.calls.live.store t.store ∧ BoxOracle.Response oracle (box s) l o t := by
  have free : HostBox.clear s.host.calls (call l i o) = true := by
    unfold HostBox.clear
    rw [live.shared]
    exact (Bool.and_eq_true_iff.mp quiet).1
  obtain ⟨t,ran,post,answer⟩ := BoxOracle.checked (s := box s) live.model stock ok oracle
  simp only [BoxOracle.perform,BoxOracle.select,bindOk,reqOk,mustOk,pureOk] at ran
  obtain ⟨_,_,_,put,eq⟩ := ran
  cases eq
  obtain ⟨tickets,fixed⟩ := stable live.tickets ok put
  refine ⟨t,?_,⟨live.active,live.shared,?_,post,tickets⟩,fixed,answer⟩
  · simp only [BoxOracle.check,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨ty,decl,_⟩ := ok
    obtain ⟨skip,take⟩ := dispatch (l := l) (o := o) decl
    rw [HostReserve.perform,if_neg (by simp [skip]),HostBox.perform,if_pos take]
    simp [allocate,live.active,call,BoxOracle.select,show HostBox.clear s.host.calls
      (.Call (some l) (.Fn i) [.Value o] []) = true from free,decl,put,guard]
  · have prior := live.shape
    simp only [Calls.shape,Calls.State.acts,Machine.put,List.all_cons,live.active,Bool.and_eq_true] at prior ⊢
    exact ⟨Static.shaped closed post,prior.2⟩

end Makoto.S1.HostReserve.StaticBox
