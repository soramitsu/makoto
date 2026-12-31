import HostTypedClockRead

/-! The same clock projection works on the allocating interpreter.
    A successful allocation has an ordinary scheduler opcode and cannot
    conceal a host request. Other statement replies project exactly. -/
namespace Makoto.S1.Cooperative.Network.Typed.Clock
open Schema HostLive
open Raw.Full (number)
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {C : Type} {obs : Machine.Obs} {cur : Raw.Cursor C}
    {p : Schema.Program} {f : Func} {b : Raw.Budget}
    {m : Machine.Memory obs} {d : Machine.Change obs} {q : Raw.Config C}
    {r : Reading}

variable {S : Type} {eng : Engine S} {view : S → Machine.Memory obs}
    {s : S} {data : Raw.Full.Reply S Raw.Full.Value} {oracle : HostBox.Oracle}

def project (view : S → Machine.Memory obs) (d : Raw.Full.Reply S Raw.Full.Value) :
    Machine.Change obs := ⟨view d.data,d.advice,d.result⟩

structure Compatible (eng : Engine S) (view : S → Machine.Memory obs) : Prop where
  law : Raw.Full.Lawful eng
  statement : ∀ p f s x d, eng.perform p f s (x : Stmt).kind = .ok d →
    Machine.perform p (view s) x.kind = .ok (project view d) ∨
      Network.decode p x = .ordinary ∧ Machine.check p (view s).calls x.kind = none

theorem direct (obs : Machine.Obs) : Compatible (Machine.engine obs) id :=
  ⟨Machine.lawful obs,fun _ _ _ _ _ ok => .inl ok⟩

private theorem marked {x : Stmt}
    (alloc : HostBox.marked p x.kind = true ∨ HostReserve.marked p x.kind = true) :
    Network.decode p x = .ordinary ∧ Machine.check p m.calls x.kind = none := by
  have heap : Network.decode p x = .ordinary ∧ Machine.marked p x.kind = false := by
    cases kind : x.kind <;> try simp [HostBox.marked,HostReserve.marked,kind] at alloc
    case Call dst target args ghosts =>
      cases target with
      | Fn i =>
        cases found : p.fns[i]? with
        | none => simp [found] at alloc
        | some decl =>
          simp only [found,Option.bind_some] at alloc
          simp only [Network.decode,Machine.marked,kind,found,Option.bind_some]
          cases tag : decl.intrinsic with
          | none => simp [tag] at alloc
          | some op =>
            cases op <;> simp [tag] at alloc
            cases decl.body <;> exact ⟨rfl,rfl⟩
  refine ⟨heap.1,?_⟩
  cases check : Machine.check p m.calls x.kind with
  | none => rfl
  | some y =>
    obtain ⟨g,a⟩ := y
    have no := heap.2
    rw [(Machine.called check).1] at no
    contradiction

theorem boxed (obs : Machine.Obs) (oracle : HostBox.Oracle) :
    Compatible (HostBox.engine obs oracle) HostBox.Memory.host := by
  refine ⟨HostBox.lawful obs oracle,?_⟩
  intro p f s x d ok
  change HostBox.perform oracle p s x.kind = .ok d at ok
  unfold HostBox.perform at ok
  split at ok
  · exact .inr (marked (.inl (by assumption)))
  cases act : Machine.perform p s.host x.kind with
  | error => rw [act] at ok; contradiction
  | ok reply =>
    rw [act] at ok
    cases ok
    exact .inl rfl

theorem allocating (obs : Machine.Obs) (oracle : HostBox.Oracle) :
    Compatible (HostReserve.engine obs oracle) HostBox.Memory.host := by
  refine ⟨HostReserve.lawful obs oracle,?_⟩
  intro p f s x d ok
  change HostReserve.perform oracle p s x.kind = .ok d at ok
  unfold HostReserve.perform at ok
  split at ok
  · exact .inr (marked (.inr (by assumption)))
  exact (boxed obs oracle).statement p f s x d ok

theorem Compatible.valid (compat : Compatible eng view)
    (ok : Raw.Full.effectAt cur eng p f s q.live.stack = .ok data) :
    Valid cur p q (view s) (project view data) (inspect cur p q (view s)) := by
  cases top : q.live.stack with
  | nil => rw [top] at ok; contradiction
  | cons k tail =>
    cases k with
    | loop =>
      simp only [inspect,top]
      exact ⟨by simp [command,top,Reading.op],by simp⟩
    | block code =>
      simp only [top,Raw.Full.effectAt] at ok
      cases found : cur.fetch code with
      | none =>
        simp only [inspect,top,found]
        exact ⟨by simp [command,top,found,Reading.op],by simp⟩
      | some pair =>
        obtain ⟨x,next⟩ := pair
        rw [found] at ok
        rcases compat.statement p f s x data ok with host|⟨cmd,check⟩
        · apply Clock.valid (f := f)
          simp only [top,Raw.Full.effectAt,found]
          exact host
        · simp only [inspect,top,found,read,check]
          exact ⟨by simp [command,top,found,cmd,Reading.op],by simp⟩

#print axioms direct
#print axioms boxed
#print axioms allocating
#print axioms Compatible.valid
end Makoto.S1.Cooperative.Network.Typed.Clock
