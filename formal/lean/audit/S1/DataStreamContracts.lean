import DataStreamBranches
import DataStreamFixture

/-! A nonempty generated table for a one-call reader. The valid contract
    bounds the result tag. Changing it to promise only a present byte
    still generates a regular question. EOF refutes that question. -/
namespace Makoto.S1.Raw.Full.Calls.Series.Source
open Schema Goal HostLive
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage (Drivers)
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText Ukehi
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 18000000

open Demo

def tag : Spec := ⟨.Tag ⟨.Result,byteType,location⟩,.MathInt,location⟩
def integer (k : String) : Spec := ⟨.Int k,.MathInt,location⟩
def cmp (op : SpecBinOp) (a b : Spec) : Spec := ⟨.Binary op a b,.Bool,location⟩

def bound : Spec := cmp .And (cmp .Le (integer "0") tag) (cmp .Le tag (integer "1"))
def alwaysSome : Spec := cmp .Eq tag (integer "1")
def outOfScope : Spec := ⟨.Local 7,.Bool,location⟩

def withPost (f : Func) (e : Spec) : Schema.Program :=
  program { f with ensures := [⟨e,.SpecFile,location⟩] }

def selected : Plan := ⟨1,[0],0⟩

def test (e : Spec) : Schema.Program := withPost (reader 1 [0] 0) e

/-- A compact view used to establish a nonempty table without pinning
    any fresh variable names or generated hypotheses. -/
def count (bs : List UInt8) : Option (Schema.Program × Plan × Nat × Bool) :=
  (inspect bs).map fun (p,q,t) => (p,q,(published t).length,(published t).all solved)

theorem countTable {bs : List UInt8} {p : Schema.Program} {q : Plan}
    {n : Nat} {b : Bool} (ok : count bs = some (p,q,n,b)) :
    ∃ t, inspect bs = some (p,q,t) ∧ (published t).length = n ∧
      (published t).all solved = b := by
  simp only [count,Option.map_eq_some_iff,Prod.exists,Prod.mk.injEq] at ok
  obtain ⟨_,_,_,hit,rfl,rfl,len,all⟩ := ok
  exact ⟨_,hit,len,all⟩

theorem validReader : decodeAt 256 (bytes (test bound)) = some (test bound) := by evaluate

theorem validCount : count (bytes (test bound)) = some (test bound,selected,1,true) := by
  have parsed : Subset.readCore (bytes (test bound)) = some (test bound) := by
    rw [Subset.readExact]
    exact decodeAll_iff.mpr ⟨256,validReader⟩
  unfold count inspect Series.verify
  rw [parsed]
  cbv

theorem accepted : ∃ t,
    check (bytes (test bound)) = some (test bound,selected,t) ∧
    (published t).length = 1 ∧ Generated.AllGoals (test bound) t ∧ Packages (test bound) := by
  obtain ⟨t,run,n,all⟩ := countTable validCount
  have ok : check (bytes (test bound)) = some (test bound,selected,t) := by
    rw [check,run]
    simp [all,guard,-List.all_eq_true]
  have proved := (verified ok).2
  exact ⟨t,ok,n,proved,packages run proved⟩

theorem falseReader : decodeAt 256 (bytes (test alwaysSome)) = some (test alwaysSome) := by
  evaluate

theorem falseCount :
    count (bytes (test alwaysSome)) = some (test alwaysSome,selected,1,false) := by
  have parsed : Subset.readCore (bytes (test alwaysSome)) = some (test alwaysSome) := by
    rw [Subset.readExact]
    exact decodeAll_iff.mpr ⟨256,falseReader⟩
  unfold count inspect Series.verify
  rw [parsed]
  cbv

theorem refused : ∃ t,
    inspect (bytes (test alwaysSome)) = some (test alwaysSome,selected,t) ∧
    (published t).length = 1 ∧ check (bytes (test alwaysSome)) = none ∧
    ¬ Generated.AllGoals (test alwaysSome) t := by
  obtain ⟨t,run,n,all⟩ := countTable falseCount
  refine ⟨t,run,n,?_,?_⟩
  · rw [check,run]
    simp [all,guard,-List.all_eq_true]
  intro goals
  obtain ⟨m,eqs⟩ := (generated run).2.2.1
  letI : Meaning := m
  obtain ⟨f,index,valid⟩ := allValues run goals
  change some { reader 1 [0] 0 with ensures :=
    [⟨alwaysSome,.SpecFile,location⟩] } = some f at index
  cases index
  have bad := valid m eqs {locals := []} none ⟨alwaysSome,.SpecFile,location⟩ List.mem_cons_self
  simp only [alwaysSome,cmp,tag,integer,Goal.mean,Goal.meanBinary,Goal.judgedYes] at bad
  have math (p : Schema.Program) : Goal.isBool p .MathInt = false := by cbv
  have eof : Goal.tagged byteType (Goal.image (byteValue none)) = 0 := by cbv
  have one : "1".toInt?.getD 0 = 1 := by cbv
  simp [math,eof,one,Image.int] at bad

/-- Execution checks alone pass. Goal generation must reject the
    reference to a missing local rather than drop the obligation. -/
theorem malformed :
    Series.verify (bytes (test outOfScope)) = some (test outOfScope,selected) ∧
    inspect (bytes (test outOfScope)) = none ∧ check (bytes (test outOfScope)) = none := by
  have dec : decodeAt 256 (bytes (test outOfScope)) = some (test outOfScope) := by evaluate
  have parsed : Subset.readCore (bytes (test outOfScope)) = some (test outOfScope) := by
    rw [Subset.readExact]
    exact decodeAll_iff.mpr ⟨256,dec⟩
  unfold check inspect Series.verify
  rw [parsed]
  cbv

#print axioms malformed
#print axioms validReader
#print axioms validCount
#print axioms accepted
#print axioms falseReader
#print axioms falseCount
#print axioms refused
end Makoto.S1.Raw.Full.Calls.Series.Source
