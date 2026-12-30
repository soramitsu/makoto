import HostTypedGuardedSource
import HostTypedSymbolicArguments

/-! Each specification declares three real preconditions. In
    particular the transfer edge changes both arguments and must
    preserve the joint sum bound, even at the U64 maximum. -/
namespace Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Symbolic.Guarded.Transfer
open Schema LexRank.Fixture
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 65536

def le (a b : Spec) : Clause := ⟨Fixture.test (.Binary .Le a b),.SpecFile,sp⟩
def cap := Fixture.number (.IntMax .U64)
def guards := [le (lit "0") x,le (lit "0") y,le (Addition.plus x y) cap]
def move (k : String) : SpecFn := {Addition.transfer k with requires := guards}
def back : SpecFn := {Addition.count with requires := guards}

def source (k : String) : Schema.Program :=
  {Addition.original with specFns := [move k,back]}

def original := source "1"
def core := Calls.Series.Demo.bytes original
def witnessRows : Witnesses := [[1,0],[0,1]]

theorem ordered : Groups.check original Addition.ranks = true := by cbv
theorem regular : Receipts.Regular.permits original = true := by cbv
theorem checkedBodies : Guarded.review original Addition.hints witnessRows 16 = true := by cbv
theorem modelExists : Follows original (Groups.model original Addition.ranks) :=
  (Groups.interpreted ordered).1

theorem admission (p : Schema.Program) (m : Meaning) (g : SpecFn)
    (params : g.params = [0,1]) (clauses : g.requires = guards) (a b : Int) :
    Admitted p m g [a,b] ↔ Addition.FitsSum a b := by
  letI : Meaning := m
  have z : "0".toInt?.getD 0 = 0 := by rw [parseZero]; rfl
  simp only [Admitted,clauses,guards,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,
    forall_eq,le,lit,Fixture.number,Fixture.test,x,y,Addition.plus,cap,mean,View.given,
    params,meanBinary,Goal.compared,intOp,numeric,judgedYes,z]
  rfl

theorem sum {m : Meaning} (eqs : Follows original m) {a b : Int}
    (good : Addition.FitsSum a b) :
    @Meaning.value m 0 [.int a,.int b] = .int (a+b) ∧
    @Meaning.value m 1 [.int a,.int b] = .int (a+b) := by
  have left := Guarded.value ordered checkedBodies eqs (i := 0)
    (g := move "1") (f := Addition.sumForm) rfl rfl (xs := [a,b]) (by cbv)
    ((admission original m _ rfl rfl a b).mpr good)
  have right := Guarded.value ordered checkedBodies eqs (i := 1)
    (g := back) (f := Addition.sumForm) rfl rfl (xs := [a,b]) (by cbv)
    ((admission original m _ rfl rfl a b).mpr good)
  simpa [Form.run,Form.dot,Addition.sumForm] using And.intro left right

#print axioms ordered
#print axioms regular
#print axioms checkedBodies
#print axioms modelExists
#print axioms admission
#print axioms sum
end Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Symbolic.Guarded.Transfer
