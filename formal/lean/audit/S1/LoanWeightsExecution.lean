import LoanWeightsChecked
import CoreVCMixedMachine

/-! Run the checked scalar projection from the arithmetic evidence in
files 17 through 24 of the combined release. The previous scalar Core
supplies the procedure bodies and regenerated formulas. -/
namespace Makoto.S1.Bridge.LoanGoals.LoanWeights
open CoreVC CoreVC.Native CoreVC.Native.Example
open CoreVC.Native.Example.CheckedMixed
set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 30000000

theorem Witness.scalar_valid {k e raw us rs cs s item} {g : Goal}
    (h : Witness k e raw us rs cs s item)
    (bs : s.ctx.bs = g.binders)
    (claim : Link s.ctx s.depth .formula g.claim s.claim)
    (hyps : Each (Link s.ctx s.depth .formula) g.hyps s.ps) : g.valid := by
  obtain ⟨_,_,_,_,packed,_,ok⟩ := h.projected
  exact accepted k bs claim hyps packed ok

/-- An inventory certificate records exactly one expanded statement and
one combined file per goal in the scalar program. The linked trees are
those whose ordered rows were checked against that file's weights. -/
inductive Covers (k : NativeProof.DirectAffineGoal.Kernel) :
    List Goal → List NativeProof.EvidenceReplay.Bytes → List NativeProof.EvidenceReplay.Cert →
    List (Expanded × List Nat) → Prop where
  | nil : Covers k [] [] [] []
  | cons {g : Goal} {c : NativeProof.EvidenceReplay.Cert} {raw rs cs s item gs fs xs bs}
      (h : Witness k c.toExpected raw c.weights rs cs s item)
      (matchGoal : matchesGoal g item.1 item.2 = true)
      (names : s.ctx.bs = g.binders)
      (claim : Link s.ctx s.depth .formula g.claim s.claim)
      (hyps : Each (Link s.ctx s.depth .formula) g.hyps s.ps)
      (tail : Covers k gs fs xs bs) :
      Covers k (g::gs) (raw::fs) (c::xs) (item::bs)

theorem Covers.valid {k gs fs xs bs} (h : Covers k gs fs xs bs) : Bridge.Valid gs := by
  induction h with
  | nil => simp [Bridge.Valid]
  | cons row _ names claim hyps _ ih =>
    exact valid_cons (row.scalar_valid names claim hyps) ih

theorem Covers.execute {k fs xs bs} {inv : Inventory} {p : Schema.Program} {i : Nat}
    {f : Schema.Func} {cs : List Entry.Command}
    (h : Covers k inv.goals fs xs bs)
    (start : p.entry = some i) (pos : p.fns[i]? = some f)
    (shape : Entry.shape p i f = true)
    (seen : Entry.program f = some cs) (safe : Entry.scan p f cs [] = some ())
    (generated : MixedEntry.goals p i f = some inv.goals) (layout : formatted inv = true) :
    MixedEntry.Correct p := by
  have good := Calls.Mixed.sound
    ((Calls.Mixed.accepted_iff (ds := Entry.table p i f)
      (r := Mixed.ranks (Entry.table p i f)) (n := 32) (inv := inv)).mpr
      ⟨generated,layout⟩) h.valid
  exact MixedEntry.main start pos shape seen safe good

open Makoto.S1.Loans.Nested.Borrow.Sequence.Certificates.Link.Combined in
theorem rows : Covers kernel observed.goals (evidence.drop 16) (certificates.drop 16) combined := by
  refine .cons (g := Example.Goal0.goal) Row17.checked (by decide +kernel) rfl Example.Goal0.linked Example.Goal0.ordered ?_
  refine .cons (g := Example.Goal1.goal) Row18.checked (by decide +kernel) rfl Example.Goal1.linked Example.Goal1.ordered ?_
  refine .cons (g := Example.Goal2.goal) Row19.checked (by decide +kernel) rfl Example.Goal2.linked Example.Goal2.ordered ?_
  refine .cons (g := Example.Goal3.goal) Row20.checked (by decide +kernel) rfl Example.Goal3.linked Example.Goal3.ordered ?_
  refine .cons (g := Example.Goal4.goal) Row21.checked (by decide +kernel) rfl Example.Goal4.linked Example.Goal4.ordered ?_
  refine .cons (g := Example.Goal5.goal) Row22.checked (by decide +kernel) rfl Example.Goal5.linked Example.Goal5.ordered ?_
  refine .cons (g := Example.Goal6.goal) Row23.checked (by decide +kernel) rfl Example.Goal6.linked Example.Goal6.ordered ?_
  refine .cons (g := Example.Goal7.goal) Row24.checked (by decide +kernel) rfl Example.Goal7.linked Example.Goal7.ordered ?_
  exact .nil

theorem scalar : Bridge.Valid observed.goals := rows.valid

theorem entire : MixedEntry.Correct prog :=
  rows.execute (inv := observed) start at_entry shape read_entry scan generated formatted_ok

theorem core :
    (∃ p, Windows.CoreBytes.Projected raw Schema.decode p) ∧
    ∀ p, Windows.CoreBytes.Projected raw Schema.decode p → MixedEntry.Correct p := by
  have read : Windows.CoreBytes.Projected raw Schema.decode prog :=
    ⟨256,json,encoded,decoded⟩
  exact ⟨⟨prog,read⟩,fun _ seen => read.unique seen ▸ entire⟩

private theorem result {x v : Int} {t : State} (answer : Calls.Answer count decl [x] t v) :
    v = x := by
  have post := answer.2.2.1
  have same := answer.2.2.2.2 0 (by rw [show count.params.length = 1 by core_refl]; decide)
  rw [show decl.post = [.bin .eq .result (.localVar 0)] by core_refl] at post
  simp [CoreVC.TrueAt,CoreVC.eval,Bridge.compute,same,Bridge.initial] at post
  exact post

theorem all_inputs (x : Int) (h : 0 ≤ x ∧ x ≤ 255) :
    ∃ t, Calls.Answer count decl [x] t x ∧
      ∀ out, Calls.Mixed.Runs prog 5 [x] out ↔ out = (t,x) := by
  have notMain : prog.entry ≠ some 5 := by decide +kernel
  have fn : prog.fns[5]? = some count := by core_refl
  have read : body count = some decl := by core_refl
  obtain ⟨b,seen,total⟩ := entire.1 5 count (by decide) notMain fn
  cases Option.some.inj (read.symm.trans seen)
  obtain ⟨t,v,_,answer,_,unique⟩ := total [x] (admitted x h)
  have eq := result answer
  subst v
  exact ⟨t,answer,unique⟩

theorem safe (x : Int) (h : 0 ≤ x ∧ x ≤ 255) :
    ∃ t, Calls.Answer count decl [x] t x ∧
      Machine.Safe prog t ⟨[.block count decl.stmts], initial [x]⟩ := by
  have notMain : prog.entry ≠ some 5 := by decide +kernel
  have fn : prog.fns[5]? = some count := by core_refl
  have read : body count = some decl := by core_refl
  obtain ⟨t,v,es,answer,good,all⟩ := FullTrace.procedure entire.1
    (by decide) notMain fn read (admitted x h)
  have eq := result answer
  subst v
  exact ⟨t,answer,Machine.resume ((all t es).mpr ⟨rfl,rfl⟩) good [] ⟨0,.halted⟩⟩

end Makoto.S1.Bridge.LoanGoals.LoanWeights
