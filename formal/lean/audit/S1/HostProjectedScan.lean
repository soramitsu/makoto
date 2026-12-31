import HostProjectedIndex

/-! Check whole straight-line bodies, admitting dynamic index checks and
    reservations at projected places in addition to structural assignments
    and drops. The exit check uses the declared function and its loans. -/
namespace Makoto.S1.HostReserve.Projected
open Schema Raw Full HostLive
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {st mid u : Static.St} {s h t : Store}
    {k : StmtKind} {dst i fresh : Nat} {q : Schema.Place} {o : Schema.Operand}

open StaticBox.Lap.Nested
open StaticBox HostBox
variable {obs : Machine.Obs} {a : Request obs} {m z : HostBox.Memory obs}
    {site fuel tick fid : Nat} {loc : Schema.Span} {x next : Window}
    {bytes : List UInt8} {code : Block}

def advance (p : Schema.Program) (f : Func) (st : Static.St) (op : StmtKind) :
    Option Static.St :=
  match op with
  | .BoundsCheck .. => do
    guard (Calls.gentle f op)
    Static.atomic p f st op
  | .Call .. => do
    guard (extra op)
    return (← compile p f st op).2
  | _ => Field.localCheck p f st op

def scan (p : Schema.Program) (f : Func) : Static.St → Block → Bool
  | _,[] => false
  | st,[x] => Across.exit p f st x.kind
  | st,x::y::tail => match advance p f st x.kind with
    | some v => scan p f v (y::tail)
    | none => false

def verify (bytes : List UInt8) (fid : Nat) : Option (Schema.Program × Func) := do
  let p ← Raw.decodeAll bytes
  let f ← p.fns[fid]?
  let code ← f.body
  guard (Calls.declared p f && scan p f (Static.begin f) code)
  return (p,f)

theorem verified (ok : verify bytes fid = some (p,f)) :
    ∃ code, Raw.decodeAll bytes = some p ∧ p.fns[fid]? = some f ∧
      Calls.declared p f = true ∧ f.body = some code ∧ scan p f (Static.begin f) code = true := by
  simp only [verify,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Bool.and_eq_true,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨_,read,_,fn,code,body,_,⟨decl,checked⟩,rfl,rfl⟩ := ok
  exact ⟨code,read,fn,decl,body,checked⟩

structure Context (p : Schema.Program) (f : Func) (a : Request obs) (st : Static.St)
    (m : HostBox.Memory obs) : Prop where
  standing : Calls.Stands p f m.host.calls.live
  frame : StaticSite.Frame p f (Calls.viewsOf f) st m.host.calls
  sized : Calls.Sized p f (Calls.sizes a.args) m.host.calls.live.store
  alone : m.host.calls.saved = []
  names : Storage.Named m

theorem Context.updated (h : Context p f a st m)
    (host : z.host = {m.host with calls := Machine.put m.host.calls z.host.calls.live.store})
    (fixed : Calls.Fixed p f m.host.calls.live.store z.host.calls.live.store)
    (frame : StaticSite.Frame p f (Calls.viewsOf f) u z.host.calls)
    (names : Storage.Named z) : Context p f a u z := by
  refine ⟨?_,frame,h.sized.fixed fixed,?_,names⟩
  · rw [host]
    exact ⟨h.standing.fn,h.standing.views,h.standing.back⟩
  rw [host]
  exact h.alone

theorem init (decl : Calls.declared p f = true) (fn : p.fns[a.fid]? = some f)
    (args : StaticVec.arguments p f a.args = some s) :
    Context p f a (Static.begin f) (start a f s) := by
  obtain ⟨prepared,names⟩ := StaticVec.unpack args
  obtain ⟨standing,frame,sized,_⟩ :=
    StaticFlow.preparedFrame decl fn prepared a.budget a.input
  exact ⟨standing,frame,sized,rfl,names⟩

#print axioms verified
#print axioms Context.updated
#print axioms init
end Makoto.S1.HostReserve.Projected
