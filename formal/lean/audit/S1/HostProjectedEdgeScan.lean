import HostProjectedEdgeSite

/-! Scan every covered branch of the priced control graph. A
    known false test omits only the impossible successor. A successful
    scan includes each visited site before taking any successor. -/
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

abbrev Visit := Config Window → Option Nat → Callee.Stack → Option (List Question)

def follow (p : Schema.Program) (c : Config Window) (hint : Option Nat)
    (st : Callee.Stack) (visit : Visit) (b : Bool) : Option (List Question) :=
  let e := next p c b
  match e.status with
  | .running => visit e.state (carry p hint c.live.stack) (Callee.transition p st c.live.stack)
  | .returned => some []
  | _ => none

def scan (p : Schema.Program) (root : Func) : Nat → Visit
  | 0,_,_,_ => none
  | n+1,c,hint,st => do
    let now ← ask p root c st
    let visit := follow p c hint st (scan p root n)
    let left ← visit false
    let test ← choices hint c.live.stack
    let other := if test then visit true else some []
    let right ← other
    return now ++ left ++ right

variable {qs : List Question} {b : Bool}

theorem selected (ok : scan p root (n+1) c hint st = some qs)
    (allowed : b = true → choices hint c.live.stack = some true) :
    (∃ now, ask p root c st = some now ∧ now ⊆ qs) ∧
    ∃ later, follow p c hint st (scan p root n) b = some later ∧ later ⊆ qs := by
  simp only [scan,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at ok
  obtain ⟨now,read,left,lo,test,choice,right,hi,rfl⟩ := ok
  refine ⟨⟨now,read,fun _ mem => List.mem_append_left _ (List.mem_append_left _ mem)⟩,?_⟩
  cases b with
  | false => exact ⟨left,lo,fun _ mem => List.mem_append_left _ (List.mem_append_right _ mem)⟩
  | true =>
    cases choice.symm.trans (allowed rfl)
    exact ⟨right,hi,fun _ mem => List.mem_append_right _ mem⟩


variable {fuel : Nat}

theorem visited (priced : price p n c hint = some r) (space : Room a.budget fuel c r)
    (flag : Holds m.host.calls.live.store hint)
    (held : Callee.Valid a.args m.host.calls st) (ok : scan p root n c hint st = some qs)
    (path : Live machine (engine obs a.oracle) p root a.budget used c m tgt z) :
    ∃ st', Callee.Valid a.args z.host.calls st' ∧ ∃ now, ask p root tgt st' = some now ∧
      now ⊆ qs := by
  induction path generalizing n r fuel hint st qs with
  | here =>
    cases n
    · contradiction
    exact ⟨st,held,(selected ok (b := false) (by simp)).1⟩
  | @more _ c _ m _ d go _ ih =>
    cases n with
    | zero => contradiction
    | succ n =>
      obtain ⟨pos,possible⟩ := positive priced
      obtain ⟨after,k,_,child,room⟩ := down priced space flag go
      obtain ⟨_,b,allowed,agrees⟩ := events flag go.1 possible
      have time := space.time
      have height := space.stack
      have same : Raw.step machine p a.budget d.advice c = next p c b :=
        (Controls.fits (by omega) (by omega)).trans agrees
      obtain ⟨later,yes,sub⟩ := (selected ok allowed).2
      simp only [follow,← same,go.2.2.1] at yes
      obtain ⟨u,kept,now,read,part⟩ :=
        ih child room after (Callee.transitionValid held go.1) yes
      exact ⟨u,kept,now,read,fun _ mem => sub (part mem)⟩

#print axioms selected
#print axioms visited
end Makoto.S1.HostReserve.Projected.Edge
