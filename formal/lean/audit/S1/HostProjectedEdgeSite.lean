import HostProjectedEdgeSizes

/-! Generate the child claims before performing a call. The actual
    argument transfer relates every generated formula to the original
    child clause, in order, under the entry valuation. -/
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

def ask (p : Schema.Program) (root : Func) (c : Config Window) (st : Callee.Stack) :
    Option (List Question) :=
  match c.live.stack with
  | .block w :: _ =>
    match machine.fetch w with
    | some (⟨.Call _ (.Fn j) inputs _,site,_⟩,_) => do
      let g ← p.fns[j]?
      if g.body.isSome then
        guard g.intrinsic.isNone
        let env := Callee.supplied st.active inputs
        guard (limits p root g env)
        return [⟨c.live.fid,site,j,← clauses p root g env⟩]
      else return []
    | _ => some []
  | _ => some []

variable {qs : List Question} {facts : List Goal.Term}

def AtSite [Goal.Meaning] (p : Schema.Program) (args : List Full.Value) (qs : List Question)
    (c : Config Window) (m : HostBox.Memory obs) : Prop :=
  ∀ x stack dst (j : Nat) inputs ghosts site loc y (g : Func) code,
    c.live.stack = .block x :: stack →
    machine.fetch x = some (⟨.Call dst (.Fn j) inputs ghosts,site,loc⟩,y) →
    p.fns[j]? = some g → g.body = some code →
    ∃ vs looks back t claims, Calls.lend p (Calls.elems p g) m.host.calls.live.store 0
      g.params inputs = some (vs,looks,back,t) ∧
      Question.mk c.live.fid site j claims ∈ qs ∧
      (Satisfied p (valuation args) claims ↔
        ∀ cl ∈ g.requires, (Goal.mean p (initial vs) cl.prop).yes) ∧ Goal.Requires p g vs

theorem atSite [Goal.Meaning] (table : CallsFlow.Family p ids)
    (ready : CallsFlow.Ready p ids root a c m)
    (paid : spent machine a.budget c = false) (space : c.saved.length + 1 < a.budget.depth)
    (stock : 0 < m.stock.length) (typed : StaticVec.arguments p root a.args = some s)
    (held : Callee.Valid a.args m.host.calls st) (pre : Goal.Requires p root a.args)
    (base : hypotheses p root = some facts)
    (generated : ∃ now, ask p root c st = some now ∧ now ⊆ qs)
    (valid : AllGoals p root facts qs) : AtSite p a.args qs c m := by
  intro x stack dst j inputs ghosts site loc y g code top found idx body
  obtain ⟨now,ok,sub⟩ := generated
  simp only [ask,top,found,idx,Option.bind_eq_bind,Option.bind_some,body,
    Option.isSome_some,if_true] at ok
  simp only [Option.bind_eq_some_iff,Static.guarded,
    Option.isNone_iff_eq_none,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,plain,_,cap,claims,read,rfl⟩ := ok
  obtain ⟨vs,looks,back,t,hit,fit⟩ := reached table ready paid space stock top found idx body plain
  have same := linked held.1 hit
  have eq := exactClaims read same
  have mem : Question.mk c.live.fid site j claims ∈ qs := sub (List.mem_singleton_self _)
  exact ⟨vs,looks,back,t,claims,hit,mem,eq,sizes (typedEntry typed) pre.1 fit (Calls.lendLength hit) same cap,
    eq.mp (applied valid typed mem (assumed base pre))⟩

#print axioms atSite
end Makoto.S1.HostReserve.Projected.Edge
