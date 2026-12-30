import HostMixedShallowThree

/-! Compose the two lowered decisions. A third frame is available
    only to the reference readers. The two-frame machine uses its
    own clock and allocation cursor at each scheduler step. -/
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

theorem six (fund : Funding req service z (position r x q y).ticks)
    (h : Context p z r x q addr cap) (shape : Counter.Layout p r x q g w)
    (filled : Filled p r x y) (mk : make p z.budget (node z r x q addr y) = some j)
    (id : req.fid = 10) (wide : 3 ≤ slice) :
    let d := serving p service level minimum slice worker mode
    let a := lowerNode (node z r x q addr y)
    let m := machine p req.budget req.oracle d
    Runtime p req d (.handoff a) ↔ Counter.Both.required req service m a j (code r x q) := by
  intro d a m
  have large := fund.enough
  have enough : (position r x q y).ticks+1 < z.budget.steps := by omega
  have positive : 0 < slice := by omega
  obtain ⟨which,cell⟩ := FirstWrap.Renew.slot h shape.options filled (by omega) mk
  have first := issue fund mk rfl rfl d
  have wrap := FirstWrap.packed h (sites h shape.options).1 mk which cell enough
  have second := wrapped (mode := mode) (minimum := minimum) (level := level) (worker := worker)
    fund mk rfl rfl rfl wrap positive
  have third := mutex (mode := mode) (service := service) (minimum := minimum) (level := level)
    (worker := worker) h shape.options filled mk enough wide req.budget req.oracle
  have left := three (cells := Tasks.Table.empty) (i := 1) rfl first second third
  let u := Counter.start p z r x q addr y j
  have made : make p z.budget u = some (Counter.request u) :=
    Counter.construct h shape mk which (by omega)
  have other := Counter.packed h shape mk which large
  have fourth := issued (mode := mode) (minimum := minimum) (level := level) (worker := worker)
    fund made rfl (Counter.Renew.initial shape) positive
  have fifth := counterWrap (mode := mode) (minimum := minimum) (level := level) (worker := worker)
    fund made rfl rfl rfl other (Counter.Renew.following shape (by omega) j) positive
  have sixth := counter (mode := mode) (service := service) (minimum := minimum) (level := level)
    (worker := worker) h shape filled mk which large wide req.budget req.oracle
  have right := three (cells := Tasks.Table.empty.push j.cell) (i := 2) rfl fourth fifth sixth
  rw [fund.first] at left
  rw [fund.second] at right
  refine (Offset.Alone.entry (p := p) (q := a) id d 0).trans (left.trans ?_)
  exact forall_congr' fun _ => right

theorem reduced (h : Context p (tall req) r x q addr cap) (ok : Counter.checked p = true)
    (id : req.fid = 10) (two : req.budget.depth = 2) (filled : Filled p r x y)
    (time : (position r x q y).ticks < req.budget.steps)
    (mk : make p req.budget (startNode req r x q addr y) = some j)
    (wide : 3 ≤ slice) (depth : req.budget.depth = service.budget.depth) :
    let d := serving p service level minimum slice worker mode
    let a := startNode req r x q addr y
    let m := machine p req.budget req.oracle d
    Runtime p req d (.handoff a) ↔ Counter.Both.required req service m a j (code r x q) := by
  have valid := context h service (position r x q y).ticks
  obtain ⟨_,_,shape⟩ := Counter.layoutOK valid ok
  exact six (mode := mode) (minimum := minimum) (level := level) (worker := worker)
    (z := funded req service (position r x q y).ticks)
    (funding time two depth) valid shape filled (reference two mk service) id wide

#print axioms six
#print axioms reduced
end Reader.Limit.Decision.Shallow.Choice
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
