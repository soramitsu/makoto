import HostProjectedLengthReserve

/-! Reconstruct the source slots at each step. An unsupported
    operation, including return to the caller, drops all links. -/
namespace Makoto.S1.HostReserve.Projected.Lengths
open Schema Raw Full HostLive HostBox Controls
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g root : Func} {s t : Store} {i j k n fid depth r : Nat}
    {op : StmtKind} {o : Schema.Operand} {c : Config Window} {stack : Spine Window}
    {obs : Machine.Obs} {a : Request obs} {m z : HostBox.Memory obs} {d : HostBox.Change obs}
    {ids : List Nat} {hint : Option Nat} {args : List Arg} {oracle : Heap.Oracle}
    {rel : Links} {x : Int}

def clear : Origin := fun _ => none

def origin (p : Schema.Program) (op : StmtKind) : Origin :=
  if Ranges.plain op then change op
  else if HostReserve.marked p op && extra op then some
  else match op with
  | .Call _ (.Fn j) args _ =>
    match p.fns[j]? with
    | some g => if g.intrinsic.isNone && g.body.isSome then supplied args else clear
    | none => clear
  | _ => clear

def advance (p : Schema.Program) (rel : Links) : Spine Window → Links
  | .block x :: _ =>
    match machine.fetch x with
    | some (stmt,_) => pull rel (origin p stmt.kind)
    | none => rel
  | _ => rel

theorem dropped : Back s t clear := fun _ _ _ no => nomatch no

theorem carried (ok : perform oracle p m op = .ok d) :
    Back m.host.calls.live.store d.data.host.calls.live.store (origin p op) := by
  unfold origin
  split
  · exact ordinary ‹_› ok
  split
  · rename_i hit
    obtain ⟨marked,projected⟩ := Bool.and_eq_true_iff.mp hit
    exact booked ok marked projected
  split <;> try exact dropped
  split <;> try exact dropped
  rename_i g fn
  split
  · rename_i okFn
    simp only [Bool.and_eq_true,Option.isNone_iff_eq_none,Option.isSome_iff_exists] at okFn
    obtain ⟨unit,_,body⟩ := okFn
    exact callee fn body unit ok
  exact dropped

theorem test (held : Valid m.host.calls.live.store rel)
    (ok : (engine obs oracle).branch m o = .ok d) :
    Valid d.data.host.calls.live.store rel := by
  obtain ⟨_,ran,_,eq⟩ := source (m := m) (x := Calls.branch m.host.calls o) ok
  simp only [Calls.branch,bindOk,reqOk,pureOk] at ran
  obtain ⟨_,_,_,hit,rfl⟩ := ran
  simp only [Full.branch,bindOk,mustOk] at hit
  obtain ⟨_,read,rest⟩ := hit
  split at rest <;> try contradiction
  cases rest
  rw [eq]
  intro i j x n pair a b
  exact held i j x n pair (unchanged (Calls.operandStays read) a)
    (unchanged (Calls.operandStays read) b)

theorem step (held : Valid m.host.calls.live.store rel)
    (ok : effectAt machine (engine obs oracle) p root m stack = .ok d) :
    Valid d.data.host.calls.live.store (advance p rel stack) := by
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
        exact transfer held (carried (op := pair.1.kind) (oracle := oracle) ok)

#print axioms dropped
#print axioms carried
#print axioms test
#print axioms step
end Makoto.S1.HostReserve.Projected.Lengths
