import LocalCDirectReuse

/-!
Recover disjointness even from an arbitrary successful execution of
either complete program. The argument fixes only the individual
allocator answers and input conversions. It does not require a valid
two-object allocation plan or supply the state of the empty registry.
-/
namespace NativeProof.LocalCReuse
open LocalCFrame (Visible Memory Byte)
open LocalCEvaluation (Policy Files Eval matchesFiles)
open LocalCEnter (Order)
open LocalCPrepare (Initial Valid Command count)
open LocalCAppend (Spare)
open LocalCTableInit (Zero)
open LocalCGuardLog (Difference)
open LocalCLookupIO (seq)
open LocalCRecord (Code)

def Finishes (p : Policy) (m : Memory) (f : Files) (q : Code) :=
  ∃ t r es, Eval p q m f () t r es

variable {v : Visible} {m z : Memory} {f g h : Files} {order : List (Fin 4)}
  {k l : List Byte} {c : Command} {a b : Nat} {delta : Difference}

theorem forced {p : Policy} {q r : Code} {es : List LocalCEvaluation.Event}
    (start : Eval p q m f () z h es) (entered : Entered v z k l c)
    (good : Valid c) (ka : Place a c.key) (vb : Place b c.val)
    (done : Finishes p m f (seq (seq q (pair v a b c.key c.val)) r)) :
    Plan a b c.key c.val := by
  obtain ⟨_,_,_,exec⟩ := done
  obtain ⟨_,_,_,first⟩ := firstPart exec
  obtain ⟨_,_,run⟩ := afterFirst start first
  have bound : count k l ≤ 2 := by cases k <;> cases l <;> simp [count,LocalCPrepare.used]
  exact pairPlan entered.counts bound entered.carried.outside entered.flag ka vb good.skip run

theorem finishesIff (p : Policy) (o next : Order) (rev test : Bool) (io : matchesFiles f g)
    (fresh : g 5 = LocalStdioEffects.initial 5) (different : ∀ a b, a ≠ b → delta a b ≠ 0)
    (init : Initial v m) (zero : Zero m 4384 16) (grant : Spare v m)
    (perm : order.Perm [0,1,2,3]) (first : Valid ⟨c.rows,1,1,k,l⟩) (more : 2 ≤ c.rows)
    (good : Valid c) (ka : Place a c.key) (vb : Place b c.val) :
    let apart := a+c.key.length ≤ b ∨ b+c.val.length ≤ a
    (Finishes p m f (plain v order o next rev test k l c a b) ↔ apart) ∧
    (Finishes p m g (observed v order o next rev test k l c a b delta) ↔ apart) := by
  obtain ⟨_,_,_,_,z,h,w,_,hit,left,right,_⟩ :=
    LocalCRow.afterRefusal p o rev test io fresh different init zero grant perm first
      (ins := c.insert) (r := c.refused) (fun _ => ⟨good.flag,good.attempt⟩)
  obtain ⟨counts,flag,_,_,_,empty,free⟩ :=
    available p o rev io fresh different init zero grant perm first more hit
  have entered : Entered v z k l c := ⟨hit.carried,counts,flag,empty,free⟩
  have both (apart : a+c.key.length ≤ b ∨ b+c.val.length ≤ a) :
      Finishes p m f (plain v order o next rev test k l c a b) ∧
      Finishes p m g (observed v order o next rev test k l c a b delta) := by
    obtain ⟨_,_,_,checked,_⟩ :=
      secondRow p o next rev test io fresh different init zero grant perm first more good
        (a := a) (b := b) ⟨ka,vb,apart⟩
    obtain ⟨_,_,_,_,_,_,raw,ran⟩ := checked.complete
    exact ⟨⟨_,_,_,raw⟩,⟨_,_,_,ran⟩⟩
  exact ⟨⟨fun done => (forced left entered good ka vb (r := plainReport v next) done).apart,
    fun apart => (both apart).1⟩,
    ⟨fun done => (forced right entered good ka vb (r := observedReport v next c delta) done).apart,
    fun apart => (both apart).2⟩⟩

run_cmd do
  checkNativeProofAxioms ``forced
  checkNativeProofAxioms ``finishesIff

end NativeProof.LocalCReuse
