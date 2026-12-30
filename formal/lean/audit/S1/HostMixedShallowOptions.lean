import HostMixedShallowPublication

/-! In either option switch the smaller scheduler sees the same
    branch, including status two on refusal. The next node on
    success keeps the smaller call allowance. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.Shallow.Choice
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Offset.Alone
open Wrap (lowerNode)
open FirstWrap
variable {p : Schema.Program} {a v : Mutex.Start} {j : Constructor.Request}
    {req service : HostBox.Request emptyObs} {r : Sample emptyObs} {x : Second emptyObs}
    {q : Plan} {addr : Int} {cap : Nat} {y : Trial emptyObs}
    {minimum slice level : Nat} {worker b u : Raw.Budget} {o : Heap.Oracle}
    {mode : OptionStep.Mode} {g w : Schema.Func}
variable {z : HostBox.Request emptyObs} {n : Nat}

theorem mutex (h : Context p z r x q addr cap) (ok : acceptsOption p = true)
    (filled : Filled p r x y) (mk : make p z.budget (node z r x q addr y) = some j)
    (time : (position r x q y).ticks+1 < z.budget.steps) (wide : 3 ≤ slice)
    (b : Raw.Budget) (o : Heap.Oracle) :
    let d := serving p service level minimum slice worker mode
    let u := publishedAt p z (node z r x q addr y) j
    (machine p b o d).dispatch (lowerNode u) =
      if z.oracle z.next then .next (lowerNode (Counter.start p z r x q addr y j))
      else .ret (number 2 .U8) := by
  intro d u
  let clock : Raw.Budget := ⟨(position r x q y).ticks+2+3,b.depth⟩
  have paid : (position r x q y).ticks+2+(if z.oracle z.next then 3 else 2) ≤ clock.steps := by
    unfold clock
    split <;> simp
  have fit := FirstWrap.loaded h ok filled mk
  have pos := positionAfter h (sites h ok).1 time j
  have test := (sites h ok).2.2.2.2.1
  have active := FirstWrap.active h ok filled time mk
  obtain ⟨_,seen,_,_,branch⟩ := FirstWrap.switched h ok filled d time paid
  rw [Option.some.inj (seen.symm.trans mk)] at branch
  split
  next yes =>
    rw [if_pos yes] at branch
    exact selected (mode := mode) fit pos test active wide branch.1 (Nat.le_refl _)
      b o service minimum level worker
  next no =>
    rw [if_neg no] at branch
    obtain ⟨v,ran,cost,_⟩ := branch
    exact selected (mode := mode) fit pos test active wide ran
      (Nat.le_trans (Nat.le_of_eq cost) (Nat.le_succ _)) b o service minimum level worker

theorem counter (h : Context p z r x q addr cap) (shape : Counter.Layout p r x q g w)
    (filled : Filled p r x y) (mk : make p z.budget (node z r x q addr y) = some j)
    (which : j.atSite = Decision.instruction)
    (time : (position r x q y).ticks+2+3+1 < z.budget.steps)
    (wide : 3 ≤ slice) (b : Raw.Budget) (o : Heap.Oracle) :
    let d := serving p service level minimum slice worker mode
    let u := Counter.output p z (Counter.start p z r x q addr y j)
    (machine p b o d).dispatch (lowerNode u) =
      if z.oracle (z.next+1) then .next (Counter.parentAt (lowerNode (node z r x q addr y)) j
        (code r x q)) else .ret (number 2 .U8) := by
  intro d u
  let n := (position r x q y).ticks+2+3+2
  have fit := (Counter.occupied h shape filled mk which).1
  have scan := (sites h shape.options).2.2.2.2.2
  obtain ⟨_,_,_,_,_,_,_,answer,_,_,pos⟩ := Counter.completed h shape mk which time d
  have slots : OptionStep.Present u .atomic := by
    change (u.aux 14).isSome = true
    rw [answer]
    rfl
  have branch := Counter.switched (b := ⟨n+3,b.depth⟩) h shape filled mk which time (Nat.le_refl _) d
  split
  next yes =>
    rw [if_pos yes] at branch
    have hit := selected (mode := mode) fit pos scan slots wide branch.1 (Nat.le_refl _)
      b o service minimum level worker
    have frame : Counter.readyAt (code r x q) n u =
        Counter.parentAt (node z r x q addr y) j (code r x q) :=
      Counter.frame (p := p) (req := z) (r := r) (x := x) (q := q)
        (addr := addr) (y := y) which
    change (machine p b o d).dispatch (lowerNode u) =
      .next (lowerNode (Counter.readyAt (code r x q) n u)) at hit
    rw [frame] at hit
    exact hit
  next no =>
    rw [if_neg no] at branch
    obtain ⟨v,ran,_,cost,_⟩ := branch
    exact selected (mode := mode) fit pos scan slots wide ran (Nat.le_of_eq cost)
      b o service minimum level worker

#print axioms mutex
#print axioms counter
end Reader.Limit.Decision.Shallow.Choice
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
