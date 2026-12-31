import HostHeapFieldLabels

/-! Non-arithmetic value production, projected reassignment and consumption
    preserve the backing-name condition without a new allocator event. -/
namespace Makoto.S1.HostReserve.StaticBox.Lap.Nested.Field
open Early (Fits Exits Back)
open Unwind (Jump Result Scan merged joined result Allowed)
open Storage (Named Valid Keep)
open StaticVec (label)
open Schema Raw Full HostLive HostBox
open Across (point put path Cost)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def dataOp : StmtKind → Bool
  | .Let _ rv => structural rv
  | .Assign .. | .Drop _ => true
  | _ => false

variable {s : Store} {f : Func} {op : StmtKind} {why : Full.Fault} {d : Full.Change}

theorem quiet (ok : dataOp op = true) (bad : Full.perform f s op = .error why) :
    why = .invalid := by
  by_cases eq : why = .invalid
  · exact eq
  cases op <;> try contradiction
  all_goals simp only [Full.perform,bindError,mustError,pureError,reqError,
    eq,and_false,exists_false,or_false] at bad
  exact failed ok bad

theorem keeps (names : Valid s) (ok : dataOp op = true)
    (hit : Full.perform f s op = .ok d) : Valid d.data := by
  cases op <;> try contradiction
  all_goals simp only [Full.perform,bindOk,mustOk,reqOk,pureOk] at hit
  case Let =>
    obtain ⟨⟨v,t⟩,made,_,saved,rfl⟩ := hit
    obtain ⟨val,valid⟩ := computed names ok made
    exact assignEvery valid val saved
  case Assign =>
    obtain ⟨_,_,_,_,⟨v,t⟩,take,_,saved,rfl⟩ := hit
    obtain ⟨val,valid⟩ := Storage.operand names take
    exact assignEvery valid val saved
  case Drop =>
    obtain ⟨_,gone,rfl⟩ := hit
    exact dropEvery names rfl gone

#print axioms quiet
#print axioms keeps
end Makoto.S1.HostReserve.StaticBox.Lap.Nested.Field
