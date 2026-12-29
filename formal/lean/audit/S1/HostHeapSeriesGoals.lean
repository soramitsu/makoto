import HostHeapShallow
import HostHeapContracts
import HostHeapSmaller

/-! Transfer the checked series to the original host and allocation
    contract. The source-clause premise quantifies only over typed values
    and stores with the original external slice lengths. No dynamic
    execution, host stream, allocation cursor or budget occurs in it. -/
namespace Makoto.S1.HostReserve.StaticBox.Series
open Schema Raw Full HostLive HostBox
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable [Raw.Full.Goal.Meaning] {obs : Obs} {p : Schema.Program} {f : Func}
  {a : VC.Input} {code : Block} {cost : Nat} {limit : Bool}

def Clauses (p : Schema.Program) (f : Func) (args : List Full.Value) :=
  ∀ (m : Calls.State) (v : Full.Value),
    Static.Has p false f.ret v → StaticFlow.Origin.lengths ⟨f,args⟩ p m →
    Raw.Full.Goal.Promises p f args m.live.store v

def depthFor (code : Block) (cost : Nat) : Nat :=
  if code.length < cost then 2 else 1

theorem generate (index : p.fns[a.fid]? = some f) (body : f.body = some code)
    (ok : measure p f = some cost) (good : Static.Admissible p f a.args)
    (post : Clauses p f a.args) (time : cost ≤ a.budget.steps) (depth : 0 < a.budget.depth)
    (need : limit = false → depthFor code cost ≤ a.budget.depth) :
    VC.Package.goals p a obs limit (VC.Package.promises a.args) := by
  simp only [measure,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded] at ok
  obtain ⟨_,decl,_,actual,scanOk⟩ := ok
  rw [body] at actual
  cases actual
  let c : Config Window := ⟨Raw.start machine a.fid code,[],0⟩
  let store : Store := ⟨a.args ++ List.replicate (f.locals.length - a.args.length) empty,[],[]⟩
  let fuel := VC.Bound.threshold a.budget
  let request := VC.Bound.atFuel a fuel
  have initial : Raw.beginAt machine p a.fid = some c := by simp [Raw.beginAt,index,body,c]
  have prep : Calls.prepare p f a.args = some store := StaticFlow.initialized decl good
  obtain ⟨standing,frame,long,_⟩ := StaticFlow.preparedFrame decl index prep a.budget a.input
  refine ⟨depth,f,c,store,index,initial,prep,VC.every.mpr (fun oracle tape => ?_)⟩
  let s := VC.attach (VC.boot request f store) tape
  have sync : Calls.Synced a.budget c s.host.calls := Calls.bootSynced depth initial
  have stock : s.stock.length = fuel := List.length_range'
  have enough : cost ≤ fuel := by unfold fuel VC.Bound.threshold; omega
  have room : c.ticks+cost ≤ a.budget.steps := by simpa [c] using time
  change VC.accept limit (VC.Bound.visiblePost (VC.Package.promises a.args) p f)
    (drive machine (HostReserve.engine obs oracle) p f a.budget fuel c s)
  by_cases fits : depthFor code cost ≤ a.budget.depth
  · have deep : cost ≠ code.length → 2 ≤ a.budget.depth := by
      have len := costs scanOk
      intro ne
      simpa [depthFor,show code.length < cost by omega] using fits
    obtain ⟨out,ran,_,_,_,_,_,typed,lengths⟩ :=
      measured (s := s) decl standing frame long sync rfl rfl (machine.init code) scanOk
        room deep enough (Nat.le_of_eq stock.symm) oracle
    rw [ran]
    exact post _ _ typed lengths
  have short : code.length < cost := by
    apply Classical.byContradiction
    intro no
    simp [depthFor,no] at fits
    omega
  have empty : s.host.calls.room = 0 := by
    change a.budget.depth-1 = 0
    simp [depthFor,short] at fits
    omega
  obtain ⟨site,ticks,cut⟩ := shallow (s := s) (c := c) (Calls.declaredParts decl).2.1
    standing frame empty rfl (machine.init code) scanOk short room enough (Nat.le_of_eq stock.symm) oracle
  rw [cut]
  exact ⟨rfl,by cases limit <;> first | rfl | exact (fits (need rfl)).elim⟩

end Makoto.S1.HostReserve.StaticBox.Series
