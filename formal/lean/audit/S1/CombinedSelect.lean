import CombinedSample
import CombinedGeneral

/-! The concrete Forward package both forwards a box through its child
    and writes through a loan in that invocation. The test selects an
    actual input payload. The proof quantifies over every input word. -/
namespace Makoto.S1.CoreVC.Native.Combined.Sample
open Bridge
set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 100000000

def P := Linear.OpenBoxes.program table
def args : List Owned.Actual := [⟨.Value,.reg 0⟩,⟨.RefMut,.reg 2⟩,⟨.Ref,.reg 3⟩]
def yesBranch : Mutable.Cmd :=
  .seq (.atom (.put 5 8 (.reg 6))) (.seq .skip (.ret 7 (some (.reg 8))))
def noBranch : Mutable.Cmd :=
  .seq (.atom (.put 8 9 (.reg 1))) (.seq .skip (.ret 10 (some (.reg 9))))
def choice : Mutable.Cmd :=
  .seq (.atom (.cmp 3 7 .gt (.reg 4) (.num 0)))
    (.seq (.branch 4 (.reg 7) yesBranch .skip) noBranch)

theorem shape : forward.fn.body =
    .seq (.atom (.call 0 (some 5) 5 args))
      (.seq (.atom (.put 1 6 (.reg 5)))
        (.seq (.atom (.check 2 (.binary .eq (.reg 2) (.reg 3)))) choice)) := by core_refl

theorem passBody : (P.lookup 5).body =
    .seq (Mutable.code 5 (.put 0 1 (.reg 2))) (Mutable.finish 5 1 (some (.reg 0))) := by
  core_refl

def source (x y dst src n : Int) := initial [x,y,dst,src,n]
def after (x y dst src n : Int) := Mutable.outgoing args (some 5) (source x y dst src n)
  (Bridge.set (initial [x,dst,src]) 1 src) x
def words (x y dst src n : Int) := Bridge.set (after x y dst src n) 6 x
def flag (x y dst src n z : Int) := Bridge.set (words x y dst src n) 7 z
def ran (cmd : Mutable.Cmd) (s : State) (v src : Int) :=
  ∃ t g, Makoto.S1.Run P (Mutable.execute 6 forward.fn cmd) s t (.ret v) g ∧
    t 2 = some src ∧ t 3 = some src

theorem invoke (x y dst src n : Int) (hs : wf src) :
    Makoto.S1.Run P (Mutable.code 6 (.call 0 (some 5) 5 args)) (source x y dst src n)
      (after x y dst src n) .next (True ∧ True) := by
  have child : Makoto.S1.Run P (P.lookup 5).body (initial [x,dst,src])
      (Bridge.set (initial [x,dst,src]) 1 src) (.ret x) (True ∧ True) := by
    rw [passBody]
    exact .seq (.yes (show (true && decide (wf src)) = true by simp [hs]) (.act rfl))
      (.yes rfl .ret)
  exact .yes rfl (.call child)

theorem selects (x y dst src n : Int) (hx : wf x) (hy : wf y) :
    ran choice (words x y dst src n) (if n > 0 then x else y) src := by
  have kind7 : argKind forward.fn.base (.reg 7) = some true := by core_refl
  have first : ∀ z : Int, compute .gt n 0 = z → wf z →
      Makoto.S1.Run P (Mutable.execute 6 forward.fn (.atom (.cmp 3 7 .gt (.reg 4) (.num 0))))
        (words x y dst src n) (flag x y dst src n z) .next True := by
    rintro z rfl bound
    exact .yes (show (true && true && decide (wf (compute .gt n 0))) = true by simp [bound]) (.act rfl)
  have test : ∀ z, z = 0 ∨ z = 1 →
      decide (good forward.fn.base (flag x y dst src n z) (.reg 7) true) = true :=
    fun _ h => decide_eq_true ⟨rfl,kind7,h⟩
  split
  · rename_i positive
    have ft : (true && decide (wf x)) = true := by simp [hx]
    exact ⟨_,_,.seq (first 1 (by simp [compute,positive]) (by decide))
      (.stop (.yes (test 1 (.inr rfl)) (.yes rfl (.seq (.yes ft (.act rfl))
        (.seq .skip (.yes rfl .ret))))) (by simp)),rfl,rfl⟩
  · rename_i zero
    have ft : (true && decide (wf y)) = true := by simp [hy]
    exact ⟨_,_,.seq (first 0 (by simp [compute,zero]) (by decide))
      (.seq (.yes (test 0 (.inl rfl)) (.no rfl .skip))
        (.seq (.yes ft (.act rfl)) (.seq .skip (.yes rfl .ret)))),rfl,rfl⟩

theorem selectedReturn (x y dst src n : Int) (hx : wf x) (hy : wf y)
    (hd : wf dst) (hs : wf src) (hn : wf n) :
    ∃ out g owners, Linear.Combined.CompleteTrace table 6 forward (initial [x,y,dst,src,n]) out
        (if n > 0 then x else y) g owners ∧ g ∧ out 2 = some src ∧ out 3 = some src ∧
        ∀ i, owners i = none := by
  have all := everyWord x y dst src n hx hy hd hs hn
  have answer : ran forward.fn.body (initial [x,y,dst,src,n]) (if n > 0 then x else y) src := by
    rw [shape]
    obtain ⟨out,g,run,write⟩ := selects x y dst src n hx hy
    have ft : (true && decide (wf x)) = true := by simp [hx]
    exact ⟨out,_,.seq (invoke x y dst src n hs)
      (.seq (.yes ft (.act rfl)) (.seq .check run)),write⟩
  obtain ⟨out,g,run,left,right⟩ := answer
  obtain ⟨owners,j⟩ := (all.exactReturn _ _ _).mp run
  obtain ⟨valid,_,_,done⟩ := all.post _ _ _ _ j
  exact ⟨out,g,owners,j,valid,left,right,done⟩

theorem dispatched (n : Nat) : General.check n Example.kernel preludeBytes pkg = true := by
  have packed' : Windows.CoreBytes.encode 256 json = some (Verify.packBytes octets) := by rw [packed,encoded]
  have route : General.scalar prog = false := by core_refl
  change (General.inspect n Example.kernel preludeBytes pkg).getD false = true
  have pass : General.inspect n Example.kernel preludeBytes pkg = some true := by
    simp only [General.inspect,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨json,parsed,prog,decoded,packed',by rw [General.dispatch,route]; exact accepted⟩
  rw [pass]
  rfl

#print axioms shape
#print axioms passBody
#print axioms invoke
#print axioms selects
#print axioms selectedReturn
#print axioms dispatched
end Makoto.S1.CoreVC.Native.Combined.Sample
