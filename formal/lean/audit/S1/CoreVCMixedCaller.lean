import CoreVCMixedAuthenticated
import CoreVCMixedMachine

/-! Resolve both calls from the all-input theorem. Unfold only the
four raw entry instructions and leave the two loop runs symbolic. -/
namespace Makoto.S1.CoreVC.Native.Example.CheckedMixed
open Bridge
open Calls.Mixed (direct)
open MixedEntry (Finishes Trace)
set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 100000000

def statements := entry.body.getD []
def result := Bridge.set (Bridge.set (Bridge.set (Bridge.set (initial []) 0 9) 1 9) 2 255) 3 255
private def literalArg (s : String) : List Schema.Arg := [.Value (.Const (.Int s .U8))]

private def instr0 := (statements[0]?).get (by core_refl)
private def instr1 := (statements[1]?).get (by core_refl)
private def instr2 := (statements[2]?).get (by core_refl)
private def instr3 := (statements[3]?).get (by core_refl)

private theorem run_entry {run : Calls.Runner} {l r : State} (d : Nat)
    (first : run 5 [9] = some (l,9)) (second : run 5 [255] = some (r,255)) :
    Calls.Mixed.execute run entry d 5 statements.dropLast (initial []) = some result ∧
    MixedEntry.events run entry commands (initial []) =
      some [⟨5,[9],l,9⟩,⟨5,[255],r,255⟩] := by
  have code : statements.dropLast = [instr0,instr1,instr2,instr3] := by core_refl
  have ca : Calls.Mixed.decode entry instr0 =
      some (.basic (.inr ⟨0,5,literalArg "9"⟩)) := by core_refl
  have cb : Calls.Mixed.decode entry instr1 =
      some (.basic (.inl (.write 1 (.num .U16) (.localVar 0) false true))) := by core_refl
  have cc : Calls.Mixed.decode entry instr2 =
      some (.basic (.inr ⟨2,5,literalArg "255"⟩)) := by core_refl
  have ce : Calls.Mixed.decode entry instr3 =
      some (.basic (.inl (.write 3 (.num .U16) (.localVar 2) false true))) := by core_refl
  have op9 (s : State) : Calls.readArgs entry s (literalArg "9") = some [9] := by rfl
  have op255 (s : State) : Calls.readArgs entry s (literalArg "255") = some [255] := by rfl
  have dst0 : slot entry 0 = some (.num .U16) := by core_refl
  have dst2 : slot entry 2 = some (.num .U16) := by core_refl
  have small : (Scalar.num .U16).fits 9 := by decide
  have large : (Scalar.num .U16).fits 255 := by decide
  have atWrite (s : State) (i : Nat) (x : Int) : Bridge.set s i x i = some x := by simp [Bridge.set]
  constructor
  · rw [code]
    simp [Calls.Mixed.execute,ca,cb,cc,ce,Calls.Mixed.performOp,Calls.step,Calls.call,
      perform,eval,op9,op255,first,second,dst0,dst2,small,large,atWrite,guard,result]
  · have code' : commands = [.call 0 5 (literalArg "9"),.copy 1 0,
        .call 2 5 (literalArg "255"),.copy 3 2,.finish] := by core_refl
    rw [code']
    simp [MixedEntry.events,op9,op255,first,second,atWrite]

theorem concrete :
    ∃ l r depth, Calls.Answer count decl [9] l 9 ∧ Calls.Answer count decl [255] r 255 ∧
      MixedEntry.Stable prog entry statements commands depth result
        [⟨5,[9],l,9⟩,⟨5,[255],r,255⟩] ∧
      (∀ t, Finishes prog entry statements t ↔ t = result) ∧
      (∀ es, Trace prog entry commands es ↔ es = [⟨5,[9],l,9⟩,⟨5,[255],r,255⟩]) := by
  obtain ⟨l,leftAnswer,left⟩ := all_inputs 9 (by decide)
  obtain ⟨r,rightAnswer,right⟩ := all_inputs 255 (by decide)
  obtain ⟨m,d,a⟩ := Calls.Mixed.unmonitored ((left _).mpr rfl)
  obtain ⟨n,e,b⟩ := Calls.Mixed.unmonitored ((right _).mpr rfl)
  let k := max 5 (max m n)
  let depth := max d e
  have first := Calls.Mixed.extends_direct prog (show m ≤ k by unfold k; omega) (Nat.le_max_left d e) a
  have second := Calls.Mixed.extends_direct prog (show n ≤ k by unfold k; omega) (Nat.le_max_right d e) b
  obtain ⟨ran,observed⟩ := run_entry depth first second
  have finish : Finishes prog entry statements result :=
    ⟨k,depth,.inr (Calls.Mixed.execute_extends (Calls.Mixed.extends_direct prog (Nat.le_refl _)
      (Nat.le_refl _)) (Nat.le_refl _) (Nat.le_max_left 5 (max m n)) ran)⟩
  have trace : Trace prog entry commands [⟨5,[9],l,9⟩,⟨5,[255],r,255⟩] := ⟨k,depth,.inr observed⟩
  obtain ⟨i,f,raw,cs,bound,t,es,index,found,_,read,_,seen,_,_,_,stable,only,each⟩ := entire.2
  cases Option.some.inj (start.symm.trans index)
  cases Option.some.inj (at_entry.symm.trans found)
  cases Option.some.inj ((show entry.body = some statements by core_refl).symm.trans read)
  cases Option.some.inj (read_entry.symm.trans seen)
  cases (only _).mp finish
  cases (each _).mp trace
  exact ⟨l,r,bound,leftAnswer,rightAnswer,stable,only,each⟩

theorem slots : ∃ t, Finishes prog entry statements t ∧
    [t 0,t 1,t 2,t 3] = [some 9,some 9,some 255,some 255] := by
  obtain ⟨_,_,_,_,_,_,only,_⟩ := concrete
  exact ⟨result,(only _).mpr rfl,rfl⟩

theorem all_calls :
    ∃ es, (∀ e ∈ es, Entry.Answered prog e) ∧
      ∀ u ys, FullTrace.Eval prog (.block entry statements.dropLast (initial [])) u ys ↔
        u = result ∧ ys = es := by
  obtain ⟨_,_,d,_,_,stable,_⟩ := concrete
  have done := (stable (max 32 commands.length) d
    (Nat.le_max_left ..) (Nat.le_max_right ..) (Nat.le_refl _)).1.1
  obtain ⟨es,ran,valid⟩ := FullTrace.fromBlock (FullTrace.covered entire.1 _ _) done
  exact ⟨es,valid,fun u ys => ⟨fun h => FullTrace.unique h ran,fun ⟨e,q⟩ => e ▸ q ▸ ran⟩⟩

theorem machine :
    Machine.Total prog ⟨[.block entry statements.dropLast],initial []⟩ result := by
  obtain ⟨es,good,run⟩ := all_calls
  exact Machine.progress (Machine.resume ((run result es).mpr ⟨rfl,rfl⟩) good [] ⟨0,.halted⟩)

#print axioms machine
#print axioms all_calls
#print axioms concrete
#print axioms slots
end Makoto.S1.CoreVC.Native.Example.CheckedMixed
