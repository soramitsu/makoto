import OpenCoreRelease
import CoreVCMixedCaller

namespace Makoto.S1.CoreVC.Native.OpenCore
open Bridge
open Machine (Config Label step Prefix Finishes Safe)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000
namespace Count
open Example Example.CheckedMixed Verify NativeProof Windows
set_option maxRecDepth 131072
set_option maxHeartbeats 100000000

/-- Replay the same published arithmetic payloads through the new
generator, with a structural budget of 64. -/
theorem regenerate : General.regenerate prog (General.ranks prog 64) 64 = some observed.goals :=
  by core_refl

theorem accepted64 : check (.general 64) kernel preludeBytes pkg = true := by
  have fmt : formatted (Mixed.inventory observed.goals) = true := by
    have eq : Mixed.inventory observed.goals = observed := by
      unfold Mixed.inventory
      rw [lines_aligned]
      rfl
    rw [eq]
    exact formatted_ok
  have pass : General.inspect 64 kernel preludeBytes pkg = some true := by
    simp only [General.inspect,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,Bool.and_eq_true,decide_eq_true_eq]
    have encoded' : CoreBytes.encode 256 json = some (packBytes octets) := by rw [packed,encoded]
    exact ⟨doc,manifest_read,CheckedMixed.header,header_read,refs,labels_read,json,parsed,prog,decoded,
      observed.goals,regenerate,receipts,assigned,plans,inferred,
      ⟨⟨⟨manifest_encoded,encoded',exact_names,identities⟩,named⟩,fmt⟩,replayed⟩
  change (General.inspect 64 kernel preludeBytes pkg).getD false = true
  rw [pass]
  rfl

theorem application : Ledger (.general 64) kernel preludeBytes pkg prog ∧ OpenCore.Verified prog :=
  (OpenCore.bytes accepted64).2 prog projected

theorem everyByte (x : Int) (bounds : 0 ≤ x ∧ x ≤ 255) :
    ∃ u, Calls.Answer count decl [x] u x ∧
      Returns prog 5 [x] (OpenCore.start count decl.stmts [x]) u (some x) := by
  have other : prog.entry ≠ some 5 := by decide +kernel
  have fn : prog.fns[5]? = some count := by core_refl
  have read : body count = some decl := by core_refl
  obtain ⟨u,v,answer,ran⟩ := procedure (application.2.correct [x]) (by decide)
    other fn read (admitted x bounds)
  have post := answer.2.2.1
  have same := answer.2.2.2.2 0 (by rw [show count.params.length = 1 by core_refl]; decide)
  rw [show decl.post = [.bin .eq .result (.localVar 0)] by core_refl] at post
  simp [TrueAt,eval,compute,same,initial] at post
  subst v
  exact ⟨u,answer,ran⟩

theorem entryResult :
    ∃ u, Returns prog 7 [] (OpenCore.start CheckedMixed.entry statements.dropLast []) u none ∧
      [u 0,u 1,u 2,u 3] = [some 9,some 9,some 255,some 255] := by
  obtain ⟨i,f,raw,u,e,pos,code,_,_,ran⟩ := application.2.entry
  cases Option.some.inj (e.symm.trans CheckedMixed.start)
  cases Option.some.inj (pos.symm.trans at_entry)
  cases Option.some.inj (code.symm.trans (show CheckedMixed.entry.body = some statements by core_refl))
  obtain ⟨_,path,_⟩ := ran.1
  have eq := Machine.terminal machine path rfl
  have same : u = CheckedMixed.result := congrArg Machine.Config.frame eq
  exact ⟨u,ran,by rw [same]; rfl⟩

#print axioms regenerate
#print axioms accepted64
#print axioms application
#print axioms everyByte
#print axioms entryResult
end Count
end Makoto.S1.CoreVC.Native.OpenCore
