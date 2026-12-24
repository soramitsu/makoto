import OpenBoxesSample

/-! The two actual paths in Split return different payloads. Lift both
witnesses through the accepted package to actual joint observations. -/
namespace Makoto.S1.CoreVC.Native.OpenBoxes.Sample
open Bridge
set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 100000000

def P := Linear.OpenBoxes.program table
def T (x y n z : Int) := Bridge.set (initial [x,y,n]) 3 z
def yesBranch : Mutable.Cmd :=
  .seq (.atom (.call 2 none 6 [⟨.Value,.reg 1⟩]))
  (.seq (.atom (.call 3 (some 4) 5 [⟨.Value,.reg 0⟩]))
  (.seq (.atom (.put 4 5 (.reg 4)))
  (.seq (.atom (.check 5 (.binary .gt (.reg 2) (.num 0))))
  (.seq (.atom (.put 6 6 (.reg 5))) (.ret 7 (some (.reg 6)))))))
def noBranch : Mutable.Cmd :=
  .seq (.atom (.put 8 7 (.reg 1)))
  (.seq (.atom (.put 9 8 (.reg 7)))
  (.seq (.atom (.check 10 (.binary .le (.reg 8) (.num 4294967295))))
  (.seq .skip (.ret 12 (some (.reg 8))))))

theorem shape : branch.fn.body =
    .seq (.atom (.cmp 0 3 .gt (.reg 2) (.num 0)))
      (.seq (.branch 1 (.reg 3) yesBranch .skip) noBranch) := by core_refl

theorem passBody : (P.lookup 5).body = Mutable.finish 5 0 (some (.reg 0)) := by core_refl
theorem discardBody : (P.lookup 6).body =
    .seq .skip (Mutable.finish 6 1 none) := by core_refl

def ran (cmd : Mutable.Cmd) (s : State) (v : Int) :=
  ∃ t g, Makoto.S1.Run P (Mutable.execute 7 branch.fn cmd) s t (.ret v) g

theorem onYes (x y n : Int) (hx : wf x) :
    ran yesBranch (T x y n 1) x := by
  have dropped : Makoto.S1.Run P (P.lookup 6).body (initial [y]) (initial [y]) (.ret 0)
      (True ∧ True) := by rw [discardBody]; exact .seq .skip .ret
  have passed : Makoto.S1.Run P (P.lookup 5).body (initial [x]) (initial [x]) (.ret x) True := by
    rw [passBody]
    exact .yes rfl .ret
  have ft : (true && decide (wf x)) = true := by simp [hx]
  refine ⟨_,_,.seq (.yes rfl (.call dropped)) (.seq (.yes rfl (.call passed))
    (.seq (.yes ft (.act rfl)) (.seq .check (.seq (.yes ft (.act rfl)) (.yes rfl .ret)))))⟩

theorem onNo (x y n : Int) (hy : wf y) :
    ran noBranch (T x y n 0) y := by
  have ft : (true && decide (wf y)) = true := by simp [hy]
  exact ⟨_,_,.seq (.yes ft (.act rfl)) (.seq (.yes ft (.act rfl))
    (.seq .check (.seq .skip (.yes rfl .ret))))⟩

theorem selects (x y n : Int) (hx : wf x) (hy : wf y) :
    ran branch.fn.body (initial [x,y,n]) (if n > 0 then x else y) := by
  rw [shape]
  have kind3 : argKind branch.fn.base (.reg 3) = some true := by core_refl
  have first : ∀ z : Int, compute .gt n 0 = z → wf z →
      Makoto.S1.Run P (Mutable.execute 7 branch.fn (.atom (.cmp 0 3 .gt (.reg 2) (.num 0))))
        (initial [x,y,n]) (T x y n z) .next True := by
    rintro z rfl bound
    exact .yes (show (true && true && decide (wf (compute .gt n 0))) = true by simp [bound]) (.act rfl)
  have test : ∀ z, z = 0 ∨ z = 1 → decide (good branch.fn.base (T x y n z) (.reg 3) true) = true :=
    fun _ h => decide_eq_true ⟨rfl,kind3,h⟩
  split
  · rename_i positive
    obtain ⟨_,_,yes⟩ := onYes x y n hx
    exact ⟨_,_,.seq (first 1 (by simp [compute,positive]) (by decide))
      (.stop (.yes (test 1 (.inr rfl)) (.yes rfl yes)) (by simp))⟩
  · rename_i zero
    obtain ⟨_,_,no⟩ := onNo x y n hy
    exact ⟨_,_,.seq (first 0 (by simp [compute,zero]) (by decide))
      (.seq (.yes (test 0 (.inl rfl)) (.no rfl .skip)) no)⟩

theorem selectedReturn (x y n : Int) (hx : wf x) (hy : wf y) (hn : wf n) :
    ∃ out g owners, Linear.OpenBoxes.Finish table 7 branch (initial [x,y,n]) out
        (if n > 0 then x else y) g owners ∧ g ∧ ∀ i, owners i = none := by
  have all := everyWord x y n hx hy hn
  obtain ⟨out,g,run⟩ := selects x y n hx hy
  obtain ⟨owners,j⟩ := (all.iffReturn _ _ _).mp run
  obtain ⟨valid,_,_,done⟩ := all.returns _ _ _ _ j
  exact ⟨out,g,owners,j,valid,done⟩

#print axioms shape
#print axioms passBody
#print axioms discardBody
#print axioms onYes
#print axioms onNo
#print axioms selects
#print axioms selectedReturn
end Makoto.S1.CoreVC.Native.OpenBoxes.Sample
