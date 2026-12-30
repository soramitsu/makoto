import HostProjectedRowsBound

/-! Combine the row rule with literal and whole-sequence facts.
    The checker sees only the original declarations and the flow of
    local origins. A concrete model is needed only in the proof. -/
namespace Makoto.S1.HostReserve.Projected.Rows
open Schema Raw Full HostLive HostBox Controls
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g root : Func} {s t : Store} {i j k n fid depth r : Nat}
    {op : StmtKind} {o : Schema.Operand} {c : Config Window} {stack : Spine Window}
    {obs : Machine.Obs} {a : Request obs} {m z : HostBox.Memory obs} {d : HostBox.Change obs}
    {ids : List Nat} {hint : Option Nat} {args : List Full.Value} {oracle : Heap.Oracle}
    {v w : Full.Value} {env : Lengths.Origin}
def selects (p : Schema.Program) (base : Func) (c : Config Window)
    (env : Lengths.Origin) : Bool :=
  match c.live.stack with
  | .block x::_ => match machine.fetch x with
    | some (⟨.BoundsCheck _ o q,_,_⟩,_) =>
      (p.fns[c.live.fid]?).any fun f => cert f base env o q
    | _ => false
  | _ => false

def Known (base : Func) (s : Store) (env : Lengths.Origin) :=
  ∃ (pr : Schema.Program) (vs : List Full.Value) (meaning : Goal.Meaning),
    @Goal.Requires meaning pr base vs ∧ Post.Valid vs s env

variable {base : Func}

theorem covered (ready : CallsFlow.Ready p ids root a c m)
    (held : Known base m.host.calls.live.store env)
    (checked : selects p base c env = true) : ¬ Flow.Bad c m := by
  obtain ⟨pr,vs,meaning,admits,origins⟩ := held
  obtain ⟨f,L,st,fid,saved,tick,k,rfl,h,_⟩ := ready
  rintro ⟨_,x,_,_,_,_,top,found,_,o,q,rfl,outside⟩
  have fn : p.fns[fid]? = some f := h.index ▸ h.standing.fn
  simp only [selects,top,found] at checked
  simp only [CallsFlow.pc,CallsFlow.frame,fn,Option.any_some] at checked
  exact bounded checked h.active.model origins admits outside

abbrev Facts := Lengths.Both × Lengths.Origin

def triple (base : Func) : Lengths.Tracker Facts where
  check p c E := Lengths.paired.check p c E.1 || selects p base c E.2
  nextFacts p E stack := (Lengths.paired.nextFacts p E.1 stack,Post.advance p E.2 stack)
  valid s E := Lengths.paired.valid s E.1 ∧ Known base s E.2
  safe ready holds ok := by
    rcases Bool.or_eq_true_iff.mp ok with old | extra
    · exact Lengths.paired.safe ready holds.1 old
    exact covered ready holds.2 extra
  keep holds ok := by
    obtain ⟨pair,pr,vs,meaning,admits,held⟩ := holds
    exact ⟨Lengths.paired.keep pair ok,pr,vs,meaning,admits,Post.step held ok⟩

def startFacts (f : Func) : Facts := ((Ranges.initial f,Lengths.guards f),Post.initial f)

theorem started [meaning : Goal.Meaning] (args : StaticVec.arguments p f a.args = some s)
    (admits : Goal.Requires p f a.args) : (triple f).valid s (startFacts f) := by
  have prep := (StaticVec.unpack args).1
  exact ⟨⟨Ranges.entryValid prep admits,Lengths.entryValid prep admits⟩,
    p,a.args,meaning,admits,Post.beginAt prep⟩

#print axioms covered
#print axioms started
end Makoto.S1.HostReserve.Projected.Rows
