import HostProjectedEdgeScan

/-! The edge rule is independent of any successful return. Combine
    it with the return obligations to prove the complete request result
    and all reached child preconditions for every admissible request. -/
namespace Makoto.S1.HostReserve.Projected.Edge
open Schema Raw Full HostLive HostBox Controls
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g root : Func} {s t u : Store} {i j k n fid depth r : Nat}
    {op : StmtKind} {o : Schema.Operand} {q : Schema.Place} {c : Config Window}
    {obs : Machine.Obs} {a : Request obs} {m z : HostBox.Memory obs} {d : HostBox.Change obs}
    {ids : List Nat} {hint : Option Nat} {args : List Full.Value} {oracle : Heap.Oracle}
    {site used : Nat} {loc : Schema.Span} {x y : Window} {inputs : List Arg}
    {ghosts : List Spec} {dst : Option Nat} {vs : List Full.Value} {st : Callee.Stack}
    {bytes : List UInt8} {code : Block} {paths : List Post.Path} {tgt : Config Window}
    {v w : Full.Value} {env nextEnv : Lengths.Origin} {stack : Spine Window}

variable {facts : List Goal.Term} {qs : List Question}

def emit (p : Schema.Program) (root : Func) (fid n : Nat) :
    Option (List Goal.Term × List Question) := do
  let c ← Raw.beginAt machine p fid
  let facts ← hypotheses p root
  let qs ← scan p root n c none (Callee.startFacts root).2
  guard ((goals root facts qs).all fun ob => ob.closed p)
  return (facts,qs)

theorem closed (ok : emit p root fid n = some (facts,qs)) :
    ∀ ob ∈ goals root facts qs, ob.closed p = true := by
  simp only [emit,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨_,_,_,_,_,_,_,pass,rfl,rfl⟩ := ok
  exact List.all_eq_true.mp pass

def Every [Goal.Meaning] (p : Schema.Program) (root : Func) (fid : Nat)
    (code : Block) (r : Nat) (qs : List Question) :=
  ∀ {obs : Machine.Obs} (a : Request obs) s, a.fid = fid →
    StaticVec.arguments p root a.args = some s → Goal.Requires p root a.args → Enough a r →
    ∀ used tgt z, Live machine (engine obs a.oracle) p root a.budget used
      (Flow.initialAt a code) (start a root s) tgt z → AtSite p a.args qs tgt z

theorem every [Goal.Meaning]
    (cost : Controls.measure bytes fid ids depth n = some (p,root,code,r))
    (generated : emit p root fid n = some (facts,qs))
    (valid : AllGoals p root facts qs) : Every p root fid code r qs := by
  intro obs a s eq typed pre enough used tgt z path
  cases eq
  obtain ⟨verified,first,priced⟩ := measured cost typed
  have table := (CallsFlow.verified verified).2.2.2.2.1
  have space : Room a.budget a.fuel (Flow.initialAt a code) r :=
    ⟨enough.1,by simpa [Flow.initialAt,Flow.cursor] using enough.2.1,
      by simpa [Flow.initialAt,Flow.cursor] using enough.2.2⟩
  simp only [emit,first,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,
    Static.guarded,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at generated
  obtain ⟨_,base,_,checked,_,_,rfl,rfl⟩ := generated
  have flag : Holds (start a root s).host.calls.live.store none := fun _ no => nomatch no
  have held : Callee.Valid a.args (start a root s).host.calls (Callee.startFacts root).2 :=
    ⟨Post.beginAt (StaticVec.unpack typed).1,by simp [Callee.startFacts,Callee.History]⟩
  obtain ⟨st,known,sub⟩ := visited priced space flag held checked path
  obtain ⟨_,less,paid,room⟩ := Controls.live priced space flag path
  have stock : used < (start a root s).stock.length := by
    simpa [HostBox.start,HostBox.initial] using less
  have ready := (CallsFlow.opened verified (Nat.lt_of_le_of_lt (Nat.zero_le _) enough.2.2)).1
  have after := CallsFlow.preserved table path ready (Nat.le_of_lt stock)
  exact atSite table after paid room (by have := budget path; omega)
    typed known pre base sub valid

theorem correct [Goal.Meaning]
    (made : Callee.emit bytes fid ids depth n = some (p,root,code,r,paths))
    (generated : emit p root fid n = some (facts,qs))
    (post : Post.AllGoals p root paths) (pre : AllGoals p root facts qs) :
    Post.Correct bytes p root fid r ∧ Every p root fid code r qs :=
  ⟨Callee.correct made post,every (Callee.emitted made).1 generated pre⟩

#print axioms closed
#print axioms every
#print axioms correct
end Makoto.S1.HostReserve.Projected.Edge
