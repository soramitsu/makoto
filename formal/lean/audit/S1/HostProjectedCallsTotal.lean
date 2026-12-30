import HostProjectedCallsOracle

/-! Every permitted allocation policy returns within the certified
    history bound. The ordinary activation checks supply shape and
    return typing at each step, including after arbitrary recursion. -/
namespace Makoto.S1.HostReserve.Projected.CallsFlow
open Schema Raw Full HostLive HostBox StaticBox
open StaticBox.Lap.Nested
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {st u v w inv back : Static.St}
    {op : StmtKind} {site tick depth n : Nat} {loc : Schema.Span} {post : Option Static.St}
    {xs ys code : Block} {cond : Schema.Operand} {l : Raw.Loop}
variable {g root : Func} {ids : List Nat} {i j : Nat} {dst : Option Nat} {args : List Arg}
    {ghosts : List Spec} {x y : Window} {k : Spine Window}
variable {obs : Machine.Obs} {a : Request obs} {m z : HostBox.Memory obs}
    {saved : List (Raw.Frame Window)} {L : Nat → Nat} {fid : Nat} {c : Config Window}

open Flow (cover initialAt)

theorem total (table : Family p ids) (ready : Ready p ids root a c m)
    (stock : n ≤ m.stock.length) (checked : cover obs p root a.budget n c m = true) :
    ∃ ans, drive machine (engine obs a.oracle) p root a.budget n c m = .success ans ∧
      ans.history.length ≤ n ∧ Static.Has p false root.ret ans.value := by
  induction n generalizing c m with
  | zero => contradiction
  | succ n ih =>
    obtain ⟨paid,d,hit,later⟩ := covered ready checked
    cases progress table ready paid (by omega) with
    | fault _ bad | depth _ _ bad => rw [bad] at hit; contradiction
    | go step after =>
      have used := budget (Live.more step (.here _ _))
      rw [step.1] at hit
      cases hit
      obtain ⟨ans,driveTail,bound,typed⟩ := ih after (by omega) (later step.2.2.2)
      refine ⟨{ans with choices := d.advice :: ans.choices, history := d.data :: ans.history},?_,?_,typed⟩
      · rw [drive]
        simp only [paid,Bool.false_eq_true,if_false,step.1,step.2.1,if_true,
          step.2.2.1,step.2.2.2,driveTail,Full.Outcome.before]
      exact Nat.succ_le_succ bound
    | @done z v event shape returned final typed =>
      have well : (engine obs a.oracle).shape p root z = true := shape
      have good : (engine obs a.oracle).finish p root z v = true := final
      refine ⟨⟨(Raw.step machine p a.budget {} c).state,z,v,[{}],[z]⟩,?_,Nat.succ_le_succ (Nat.zero_le n),typed⟩
      rw [drive]
      simp only [paid,Bool.false_eq_true,if_false,event,well,if_true,returned,good]

def qualify (bytes : List UInt8) (a : Request obs) (ids : List Nat) (depth : Nat) :
    Option (Schema.Program × Func × Store × Block) := do
  let (p,root,s,code) ← verify bytes a ids depth
  guard (0 < a.budget.depth)
  guard (cover obs p root a.budget a.fuel (initialAt a code) (start a root s))
  return (p,root,s,code)

theorem finishes {bytes : List UInt8} {s : Store}
    (ok : qualify bytes a ids depth = some (p,root,s,code)) :
    verify bytes a ids depth = some (p,root,s,code) ∧
    ∃ ans, entry bytes a = .success ans ∧ ans.history.length ≤ a.fuel ∧
      Static.Has p false root.ret ans.value := by
  simp only [qualify,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Prod.exists,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨_,_,_,_,pass,_,room,_,search,rfl,rfl,rfl,rfl⟩ := ok
  obtain ⟨_,_,_,_,table,_⟩ := verified pass
  obtain ⟨ready,hist⟩ := opened pass room
  rw [hist]
  exact ⟨pass,total table ready (by simp [HostBox.start,HostBox.initial]) search⟩

#print axioms total
#print axioms finishes
end Makoto.S1.HostReserve.Projected.CallsFlow
