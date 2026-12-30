import HostProjectedDutyPackage

/-! At every reachable direct call use the original lending result
    and the actual callee contract. Neither the child nor the caller
    needs to have returned for the property to hold. -/
namespace Makoto.S1.HostReserve.Projected.Duty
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
    {E : Goal.Env} {S T : Goal.Scope} {ds : List Goal.Duty} {gs : List Goal.Obligation}
    {v : Goal.View} {ρ : Goal.Valuation} {e l h : Spec} {term : Goal.Term} {σ τ : Goal.Sym}
    {cs : List Clause} {view : Nat → Goal.Image} {env : Lengths.Origin} {stack : Spine Window}

variable {fuel : Nat} {qs : List Edge.Question} {body : Block}

def Sites [Goal.Meaning] (p : Schema.Program) (tgt : Config Window)
    (z : HostBox.Memory obs) :=
  ∀ x stack dst (j : Nat) inputs ghosts site loc y (g : Func) code,
    tgt.live.stack = .block x :: stack →
    machine.fetch x = some (⟨.Call dst (.Fn j) inputs ghosts,site,loc⟩,y) →
    p.fns[j]? = some g → g.body = some code →
    ∃ vs looks back t, Calls.lend p (Calls.elems p g) z.host.calls.live.store 0
      g.params inputs = some (vs,looks,back,t) ∧
      Goal.Requires p g vs ∧ Goal.Suits p g vs ∧
      ∀ cl ∈ g.requires, Safe p (Edge.initial vs) cl.prop

theorem sites [Goal.Meaning] (ok : verify bytes depth n fuel = some p)
    (cost : Controls.measure bytes a.fid ids depth n = some (p,root,code,r))
    (every : Edge.Every p root a.fid code r qs)
    (typed : StaticVec.arguments p root a.args = some s) (pre : Goal.Requires p root a.args)
    (enough : Enough a r) (path : Live machine (engine obs a.oracle) p root a.budget used
      (Flow.initialAt a code) (HostBox.start a root s) tgt z) : Sites p tgt z := by
  intro x stack dst j inputs ghosts site loc y g decl top found idx body
  obtain ⟨vs,_,_,_,_,hit,_,_,requires⟩ :=
    every a s rfl typed pre enough used tgt z path x stack dst j inputs ghosts site loc y g decl
      top found idx body
  obtain ⟨verified,_,priced⟩ := measured cost typed
  have table := (CallsFlow.verified verified).2.2.2.2.1
  have space : Room a.budget a.fuel (Flow.initialAt a code) r :=
    ⟨enough.1,by simpa [Flow.initialAt,Flow.cursor] using enough.2.1,
      by simpa [Flow.initialAt,Flow.cursor] using enough.2.2⟩
  have flag : Holds (HostBox.start a root s).host.calls.live.store none := fun _ no => nomatch no
  obtain ⟨_,less,paid,room⟩ := Controls.live priced space flag path
  have stock : used < (HostBox.start a root s).stock.length := by
    simpa [HostBox.start,HostBox.initial] using less
  have ready := (CallsFlow.opened verified (Nat.lt_of_le_of_lt (Nat.zero_le _) enough.2.2)).1
  have after := CallsFlow.preserved table path ready (Nat.le_of_lt stock)
  have defn := (known ok).2 j g decl idx body
  obtain ⟨_,_,_,_,loan,shape⟩ := Edge.reached table after paid room (by have := budget path; omega)
    top found idx body defn.1
  cases loan.symm.trans hit
  exact ⟨_,_,_,_,hit,requires,admitted defn hit shape requires⟩

theorem package (ok : verify bytes depth n fuel = some p) :
    Raw.decodeAll bytes = some p ∧ (∀ q, Raw.Represents bytes q ↔ q = p) ∧
    (Post.bodies p).isEmpty = false ∧
    ∀ (i : Nat) (f : Func) code, p.fns[i]? = some f → f.body = some code → Defined p f ∧
      ∃ r paths, Callee.packet bytes p depth n fuel i = some (f,r,paths) ∧
        ∀ [Goal.Meaning], Post.Correct bytes p f i r ∧
          ∀ {obs : Machine.Obs} (a : Request obs) s, a.fid = i →
            StaticVec.arguments p f a.args = some s → Goal.Requires p f a.args → Enough a r →
            ∀ used tgt z, Live machine (engine obs a.oracle) p f a.budget used
              (Flow.initialAt a code) (HostBox.start a f s) tgt z → Sites p tgt z := by
  obtain ⟨prev,all⟩ := known ok
  obtain ⟨read,unique,nonempty,contracts⟩ := Edge.package prev
  refine ⟨read,unique,nonempty,?_⟩
  intro i f code idx body
  obtain ⟨r,paths,_,_,packet,_,_,proved⟩ := contracts i f code idx body
  obtain ⟨_,⟨_,found,made⟩,_⟩ := Callee.certified read packet
  cases found.symm.trans body
  refine ⟨all i f _ idx found,r,paths,packet,?_⟩
  intro meaning
  refine ⟨proved.2.2.1,?_⟩
  intro obs a s eq typed pre enough used tgt z path
  cases eq
  exact sites ok (Callee.emitted made).1 proved.2.2.2 typed pre enough path

#print axioms sites
#print axioms package
end Makoto.S1.HostReserve.Projected.Duty
