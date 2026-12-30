import ValidatorBridgeJoinObserved
import EchoCloseRun
import EchoClosure
import EchoDetach

/-! These three bodies use operations outside the host store model.
    Check the ordinary statement transfers on their original locals,
    requiring the handle declarations and call shapes independently.
    The additional rules track initialization, not scheduler outcomes. -/
namespace Makoto.S1.ValidatorBridge.Flow.Joins.Interprocedural.Service
open Schema Raw Raw.Full HostLive Static
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def slots : List Nat := [5,6,8,9,11,12,13,15,16,17,18,19,20]
def externals (p : Schema.Program) (f : Func) (mark : Bool) : Action :=
  fun k s => do
    match k with
    | .WithLock none ⟨1,[.Deref]⟩ 13 [.Shared ⟨16,[]⟩,.Shared ⟨17,[]⟩] =>
      guard (s.ready ⟨1,[]⟩ && s.ready ⟨16,[]⟩ && s.ready ⟨17,[]⟩)
      return ⟨some s,[]⟩
    | .Call (some 35) (.Fn 21) [.Shared ⟨2,[.Deref]⟩,.Value (.Const (.Int "1" .U64))] [] =>
      guard (s.ready ⟨2,[]⟩)
      return ⟨some (← Static.bind p f s 35 (.Int .U64)),[]⟩
    | .Call none (.Fn 38) [.Value (.Copy 3)] [] =>
      guard (s.ready ⟨3,[]⟩)
      return ⟨some s,[]⟩
    | .Call none (.Fn 7) [.Value (.Copy 0),.Value (.Move 1),.Value (.Move 2),.Value (.Copy 3)] [] =>
      let (_,u) ← Static.operands p f s [.Copy 0,.Move 1,.Move 2,.Copy 3]
      return ⟨some u,[]⟩
    | .Call (some 8) (.Fn 24) [.Value (.Move 7)] [] =>
      let (_,u) ← Static.operand p f s (.Move 7)
      return ⟨some (← Static.bind p f u 8 EchoShared.mutex),[]⟩
    | .Call (some 9) (.Fn 34) [.Value (.Move 8)] [] =>
      let (_,u) ← Static.operand p f s (.Move 8)
      return ⟨some (← Static.bind p f u 9 (.Option (.Shared EchoShared.mutex))),[]⟩
    | .Call (some 13) (.Fn 23) [.Value (.Const (.Int "0" .U64))] [] =>
      return ⟨some (← Static.bind p f s 13 EchoShared.atomic),[]⟩
    | .Call (some 14) (.Fn 33) [.Value (.Move 13)] [] =>
      let (_,u) ← Static.operand p f s (.Move 13)
      return ⟨some (← Static.bind p f u 14 (.Option (.Shared EchoShared.atomic))),[]⟩
    | .Call (some 20) (.Fn 35) [] [] =>
      return ⟨some (← Static.bind p f s 20 (.Int .U64)),[]⟩
    | .Call (some 31) (.Fn 32) [.Shared ⟨12,[]⟩] [] =>
      guard (s.ready ⟨12,[]⟩)
      return ⟨some (← Static.bind p f s 31 (.Shared EchoShared.mutex)),[]⟩
    | .Call (some 33) (.Fn 31) [.Shared ⟨17,[]⟩] [] =>
      guard (s.ready ⟨17,[]⟩)
      return ⟨some (← Static.bind p f s 33 (.Shared EchoShared.atomic)),[]⟩
    | .Spawn 35 14 [.Copy 27,.Move 32,.Move 34,.Copy 21] =>
      let (_,u) ← Static.operands p f s [.Copy 27,.Move 32,.Move 34,.Copy 21]
      return ⟨some (← Static.bind p f u 35 (.Option (.Task .Unit))),[]⟩
    | .Call none (.Fn 36) [.Value (.Move 39)] [] =>
      let (_,u) ← Static.operand p f s (.Move 39)
      return ⟨some u,[]⟩
    | .Call (some 42) (.Fn 21) [.Shared ⟨17,[.Deref]⟩,.Value (.Const (.Int "1" .U64))] [] =>
      guard (s.ready ⟨17,[]⟩)
      return ⟨some (← Static.bind p f s 42 (.Int .U64)),[]⟩
    | .Call (some 46) (.Fn 22) [.Shared ⟨17,[.Deref]⟩] [] =>
      guard (s.ready ⟨17,[]⟩)
      return ⟨some (← Static.bind p f s 46 (.Int .U64)),[]⟩
    | .Call (some 48) (.Fn 37) [.Value (.Const (.Int "18446744073709551615" .U64))] [] =>
      return ⟨some (← Static.bind p f s 48 (.Int .I64)),[]⟩
    | _ =>
      let out ← StaticFlow.action p f slots.contains k s
      return if mark && Machine.marked p k then {out with next := out.next.map Observation.remarked} else out

def via (p : Schema.Program) (f : Func) (mark : Bool) (check : Check) : Action :=
  fun k s => do
    guard (Calls.gentle f k)
    inspectWith p f (externals p f mark) check k s

abbrev Rows := List (Option Flow.Init)

def scan (p : Schema.Program) (f : Func) (n : Nat) (code : Block) : Option Rows := do
  let s := Static.begin f
  let first ← Observation.state p f [] s s
  let raw ← Observation.traceWith (via p f false) n code s
  guard (raw.1.next.isNone && raw.1.exits.isEmpty)
  let shadow ← Observation.traceWith (via p f true) n code s
  guard (shadow.1.next.isNone && shadow.1.exits.isEmpty)
  return some first :: (← Observation.history p f [] raw.2 shadow.2)

variable {p : Schema.Program} {f : Func} {s : St} {code : Block} {r : Rows} {n : Nat}
    {m : Bool} {t : Out}

theorem complete (ok : scan p f n code = some r) :
    (∀ flag : Bool, scanWith (via p f flag) n code (Static.begin f) = some ⟨none,[]⟩) ∧
    r.length = code.length + 1 := by
  simp only [scan,Option.bind_eq_bind,Option.bind_eq_some_iff,guarded,Bool.and_eq_true,
    Option.isNone_iff_eq_none,List.isEmpty_iff,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,_,⟨⟨a,b⟩,xs⟩,walkA,_,⟨nextA,exitA⟩,⟨⟨c,d⟩,ys⟩,walkB,_,⟨nextB,exitB⟩,_,tail,rfl⟩ := ok
  change a = none at nextA
  change b = [] at exitA
  change c = none at nextB
  change d = [] at exitB
  subst a b c d
  constructor
  · intro flag
    rw [← Observation.projected]
    cases flag <;> simp only [walkA,walkB,Option.map_some]
  · refine congrArg Nat.succ ((Observation.size tail).1.trans ?_)
    simpa only [List.length_map] using congrArg List.length (Observation.aligned walkA)

theorem lock (ok : externals p f m EchoLock.kind s = some t) :
    s.ready ⟨1,[]⟩ = true ∧ s.ready ⟨16,[]⟩ = true ∧ s.ready ⟨17,[]⟩ = true ∧
    t = ⟨some s,[]⟩ := by
  simp only [externals,EchoLock.kind,Option.bind_eq_bind,Option.bind_eq_some_iff,guarded,
    Bool.and_eq_true,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,⟨⟨one,a⟩,b⟩,rfl⟩ := ok
  exact ⟨one,a,b,rfl⟩

theorem increment (ok : externals p f m EchoClose.fetch s = some t) :
    s.ready ⟨2,[]⟩ = true ∧ ∃ u, Static.bind p f s 35 (.Int .U64) = some u ∧ t = ⟨some u,[]⟩ := by
  simp only [externals,EchoClose.fetch,Option.bind_eq_bind,Option.bind_eq_some_iff,guarded,
    Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,a,u,b,rfl⟩ := ok
  exact ⟨a,u,b,rfl⟩

theorem wake (ok : externals p f m EchoClose.notify s = some t) :
    s.ready ⟨3,[]⟩ = true ∧ t = ⟨some s,[]⟩ := by
  simp only [externals,EchoClose.notify,Option.bind_eq_bind,Option.bind_eq_some_iff,guarded,
    Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,a,rfl⟩ := ok
  exact ⟨a,rfl⟩

#print axioms complete
#print axioms lock
#print axioms increment
#print axioms wake
end Makoto.S1.ValidatorBridge.Flow.Joins.Interprocedural.Service
