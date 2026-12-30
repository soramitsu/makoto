import HostHeapStorageLocal

/-! A box can enclose a vector. A declined box drops that payload.
    A vector reservation may replace its backing name, but keeps
    its elements and every other vector's backing condition. -/
namespace Makoto.S1.HostReserve.StaticBox.Lap.Nested.Storage
open Early (Fits Exits Back)
open Unwind (Jump Result Scan merged joined result Allowed)
open StaticVec (label)
open Schema Raw Full HostLive HostBox
open Across (point put path Cost)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def Action {obs : Obs} (p : Schema.Program) (f : Func) (u : Static.St) (s : Memory obs)
    (op : StmtKind) (oracle : Oracle) (site : Nat) (loc : Span) :=
  ∃ t : BoxOracle.State,
    HostReserve.perform oracle p s op = .ok {data := commit s t} ∧
    StaticSite.Frame p f (Calls.viewsOf f) u (Machine.put s.host.calls t.store) ∧
    Calls.Fixed p f s.host.calls.live.store t.store ∧ Valid t.store ∧
    s.stock.length ≤ t.stock.length+1 ∧ Raw.plan p {} ⟨op,site,loc⟩ = .next

variable {obs : Obs} {p : Schema.Program} {f : Func} {s : Memory obs} {oracle : Oracle}
    {st u : Static.St} {op : StmtKind} {site l i j id : Nat} {loc : Span}
    {o : Schema.Operand} {ids : List Nat}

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

theorem installed {t : BoxOracle.State} (names : Named s)
    (stock : s.stock = id::ids) (run : BoxOracle.install oracle (box s) l o = some t) :
    Valid t.store := by
  simp only [BoxOracle.install,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Prod.exists,BoxOracle.delivered] at run
  obtain ⟨x,m,read,v,w,drew,_,stored,rfl⟩ := run
  obtain ⟨value,valid⟩ := Storage.operand names read
  change BoxOracle.draw oracle s.next s.stock x m = some (v,w) at drew
  rw [stock,(BoxOracle.drawn x oracle s.next m id ids).2.2] at drew
  split at drew <;> cases drew
  all_goals
    refine assignEvery (P := label) ?_ ?_ stored
    · exact valid
  · simp [Full.Value.every,label,value]
  · simp [Full.Value.every,label]

theorem boxed (names : Named s) (closed : Static.Closed p f)
    (live : StaticSite.Frame p f (Calls.viewsOf f) st s.host.calls)
    (stock : s.stock = id::ids) (ok : BoxOracle.check p f st l i o = some u)
    (quiet : Calls.gentle f (call l i o) = true) :
    Action p f u s (call l i o) oracle site loc := by
  obtain ⟨t,ran,frame,fixed,response⟩ := StaticBox.progress closed live stock ok quiet oracle
  refine ⟨t,ran,frame,fixed,?_,BoxOracle.enough response,StaticBox.nextOp ok site loc⟩
  simp only [BoxOracle.check,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨_,decl,_⟩ := ok
  obtain ⟨skip,take⟩ := dispatch (l := l) (o := o) decl
  simp only [HostReserve.perform,skip,Bool.false_eq_true,if_false,HostBox.perform,take,if_true] at ran
  split at ran <;> try contradiction
  rename_i r alloc
  have same : commit s r = commit s t := by injection ran with eq;exact congrArg (·.data) eq
  change Named (commit s t)
  rw [← same]
  simp only [HostBox.allocate,BoxOracle.select,call,Option.bind_eq_bind,Option.bind_eq_some_iff] at alloc
  obtain ⟨_,_,_,⟨⟩,_,_,_,_,put⟩ := alloc
  exact installed names stock put

theorem reserved (names : Named s) (closed : Static.Closed p f)
    (live : StaticSite.Frame p f (Calls.viewsOf f) st s.host.calls)
    (stock : s.stock = id::ids) (ok : StaticVec.check p f st l i j o = some u)
    (quiet : Calls.gentle f (HostReserve.kind l i j o) = true) :
    Action p f u s (HostReserve.kind l i j o) oracle site loc := by
  obtain ⟨a,prep,ran,frame,fixed,_⟩ := StaticVec.progress closed live stock ok quiet
    (StaticVec.whole names j) oracle
  let d := HostReserve.choose a (oracle s.next)
  refine ⟨⟨HostReserve.write s.host.calls.live.store a d id,s.next+d.asked.toNat,
      if d.grew then ids else s.stock⟩,ran,frame,fixed,?_,
    (HostReserve.flow a oracle stock).2,StaticVec.nextOp ok site loc⟩
  exact StaticVec.reserveEvery names (HostReserve.prepared prep) (oracle s.next) id

#print axioms installed
#print axioms boxed
#print axioms reserved
end Makoto.S1.HostReserve.StaticBox.Lap.Nested.Storage
