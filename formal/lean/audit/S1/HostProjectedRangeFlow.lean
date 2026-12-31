import HostProjectedRangeEffects

/-! Facts available in the active frame. A return forgets the table
    instead of confusing the caller's slots with the callee's locals. -/
namespace Makoto.S1.HostReserve.Projected.Ranges
open Schema Raw Full HostLive HostBox Controls
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g root : Func} {s t : Store} {i j k n fid depth r : Nat}
    {op : StmtKind} {o : Schema.Operand} {c : Config Window} {stack : Spine Window}
    {obs : Machine.Obs} {a : Request obs} {m z : HostBox.Memory obs} {d : HostBox.Change obs}
    {ids : List Nat} {hint : Option Nat} {args : List Arg} {oracle : Heap.Oracle}
    {facts : Facts} {x : Int}

def transform (p : Schema.Program) (facts : Facts) (op : StmtKind) : Facts :=
  if plain op then update facts op
  else match op with
  | .Call dst (.Fn j) args _ =>
    match p.fns[j]? with
    | some g =>
      if g.intrinsic.isNone && g.body.isSome then sent facts args
      else if HostReserve.marked p op && extra op then keep facts dst args
      else forget
    | none => forget
  | _ => forget

def advance (p : Schema.Program) (facts : Facts) : Spine Window → Facts
  | .block x :: _ =>
    match machine.fetch x with
    | some (stmt,_) => transform p facts stmt.kind
    | none => facts
  | _ => facts

theorem carried (held : Valid m.host.calls.live.store facts)
    (ok : perform oracle p m op = .ok d) :
    Valid d.data.host.calls.live.store (transform p facts op) := by
  unfold transform
  split
  · exact ordinary held ‹_› ok
  split <;> try exact noneValid
  split <;> try exact noneValid
  rename_i g fn
  split
  · rename_i okFn
    simp only [Bool.and_eq_true,Option.isNone_iff_eq_none,Option.isSome_iff_exists] at okFn
    obtain ⟨unit,_,body⟩ := okFn
    exact transmit held fn body unit ok
  split
  · rename_i hit
    obtain ⟨marked,projected⟩ := Bool.and_eq_true_iff.mp hit
    exact kept held ok marked projected
  exact noneValid

theorem test (held : Valid m.host.calls.live.store facts)
    (ok : (engine obs oracle).branch m o = .ok d) :
    Valid d.data.host.calls.live.store facts := by
  obtain ⟨_,ran,_,eq⟩ := source (m := m) (x := Calls.branch m.host.calls o) ok
  simp only [Calls.branch,bindOk,reqOk,pureOk] at ran
  obtain ⟨_,_,_,hit,rfl⟩ := ran
  simp only [Full.branch,bindOk,mustOk] at hit
  obtain ⟨_,read,rest⟩ := hit
  split at rest <;> try contradiction
  cases rest
  rw [eq]
  exact held.stays fun _ => Calls.operandStays read

theorem step (held : Valid m.host.calls.live.store facts)
    (ok : effectAt machine (engine obs oracle) p root m stack = .ok d) :
    Valid d.data.host.calls.live.store (advance p facts stack) := by
  cases stack with
  | nil => contradiction
  | cons phase tail =>
    cases phase with
    | loop l st first =>
      cases st with
      | head => exact test (oracle := oracle) (o := l.cond) held ok
      | top | body => cases ok; exact held
    | block w =>
      cases found : machine.fetch w with
      | none =>
        rw [effectAt,found] at ok
        cases ok
        simpa [advance,found] using held
      | some pair =>
        rw [effectAt,found] at ok
        simp only [advance,found]
        exact carried (op := pair.1.kind) (oracle := oracle) held ok

#print axioms carried
#print axioms test
#print axioms step
end Makoto.S1.HostReserve.Projected.Ranges
