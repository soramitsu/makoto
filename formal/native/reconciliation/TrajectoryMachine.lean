import TrajectoryDispatch
import TrajectoryBridges

/-! One interpreter with either projected front end. It fetches from the
loaded pages and commits register, stack and publication writes directly.
The corresponding separate caller and vector evaluators refine it on
all states, including rejected accesses and unsupported instructions. -/
namespace NiuePay.Trajectory
open Dispatch (Origin)
open RetailDecode (Effect execute updated)
open SailEntry (destination)
set_option autoImplicit false
set_option maxHeartbeats 30000000
set_option maxRecDepth 65536

def retire (i : Nat) (s : Machine) (e : Effect) : Option Machine := do
  let regs := flatten (updated e.writes (inflate s.1.regs))
  let t : Frame := ⟨e.next,regs,s.1.stack,true⟩
  match e.data with
  | none => return (t,s.2)
  | some a =>
    if a.store then
      if base ≤ a.address ∧ a.address+a.bytes ≤ base+4096 then
        return ({t with stack := write t.stack (a.address-base) a.bytes a.value},s.2)
      else
        guard (callee s.1.pc = false)
        guard (20069945 ≤ i ∧ i < 20069979 ∧
          destination ≤ a.address ∧ a.address+a.bytes ≤ destination+96)
        return (t,write s.2 (a.address-destination) a.bytes a.value)
    else return (t,s.2)

def projected (origin : Origin) (img : Image) : Next := fun i s => do
  let f := s.1
  guard (SailPath.located f.pc = true)
  let mem := if callee f.pc then memory img f.stack else
    SailEntry.data SailPiece00.pointer SailPiece00.header f.stack
  let word := RetailTrace.word RetailTraceData.pages f.pc
  let e ← Dispatch.decode origin (inflate f.regs) mem f.pc word
  retire i s e

private theorem applyRegs (r : Reg) (ws : List (Nat × Nat)) :
    flatten (applyWrites (inflate r) ws) = flatten (updated ws (inflate r)) := by rfl

theorem vectorRetire (i : Nat) (s : Machine) (h : callee s.1.pc = true) (e : Effect) :
    (commit (beginBlock s.1) e).map (fun t => (endBlock t,s.2)) = retire i s e := by
  cases data : e.data with
  | none => simp [retire,commit,beginBlock,endBlock,data,applyRegs]
  | some a =>
    cases store : a.store with
    | false => simp [retire,commit,beginBlock,endBlock,data,store,applyRegs]
    | true =>
      by_cases bound : base ≤ a.address ∧ a.address+a.bytes ≤ base+4096
      · simp [retire,commit,beginBlock,endBlock,data,store,storeOK,bound,guard,applyRegs]
      · simp [retire,commit,beginBlock,data,store,storeOK,bound,guard,h,failure]

theorem callerRetire (i : Nat) (s : Machine) (h : callee s.1.pc = false)
    (ok : SailPath.located s.1.pc = true) :
    outside i s =
      (execute (inflate s.1.regs) (SailEntry.data SailPiece00.pointer SailPiece00.header s.1.stack)
        s.1.pc (RetailTrace.word RetailTraceData.pages s.1.pc)).bind (retire i s) := by
  simp only [outside,SailEntry.compute,guard,ok,h,if_true,Option.pure_def,bind,Option.bind_some]
  cases result : execute (inflate s.1.regs)
    (SailEntry.data SailPiece00.pointer SailPiece00.header s.1.stack) s.1.pc
    (RetailTrace.word RetailTraceData.pages s.1.pc) with
  | none => rfl
  | some e =>
    cases data : e.data with
    | none => simp [retire,view,data]
    | some a =>
      cases store : a.store with
      | false => simp [retire,view,data,store]
      | true =>
        simp only [Option.bind_some,retire,view,SailEntry.base,SailEntry.write,base,write,h,
          data,store,guard,if_true,bind,Option.pure_def]
        split
        · rfl
        · split <;> rfl

theorem projection (origin : Origin) (img : Image) : projected origin img = cpu img := by
  funext i s
  by_cases ok : SailPath.located s.1.pc = true
  · simp only [projected,guard,ok,if_true,Option.pure_def,bind,Option.bind_some,
      Dispatch.faithful origin _ _ (Dispatch.loaded ok)]
    cases h : callee s.1.pc with
    | false =>
      simp only [cpu,h,Bool.false_eq_true,if_false]
      exact (callerRetire i s h ok).symm
    | true =>
      simp only [cpu,step,beginBlock,imageCode,h,ok,Bool.and_true,if_true,bind,Option.bind_some]
      cases execute (inflate s.1.regs) (memory img s.1.stack) s.1.pc
        (RetailTrace.word RetailTraceData.pages s.1.pc) with
      | none => rfl
      | some e => exact (vectorRetire i s h e).symm
  · have bad : SailPath.located s.1.pc = false := Bool.eq_false_iff.mpr ok
    cases h : callee s.1.pc <;>
      simp [cpu,projected,outside,step,imageCode,SailEntry.compute,beginBlock,h,bad,guard,failure]

#print axioms vectorRetire
#print axioms callerRetire
#print axioms projection
end NiuePay.Trajectory
