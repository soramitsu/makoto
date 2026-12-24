import LoanTrace

/-! Check the real dispatch and decrement plans in program order. The
old slot five remains available until the outer call writes its result. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Traced
open Fixture (Row)
open Sequence.Demo (atIndex)
open CoreVC.Native.Example.CheckedMixed
set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 12000000

variable {p : Schema.Program} {s : Frame} {x y u v : Row} {n : Int}

theorem sent (a : s 1 = some (rows x y u v)) :
    send s dispatch = some (suspend s,Example.outerInput x y u v) := by
  have offer := offered s x y u v
  have same : bindArray s (rows x y u v) = s := by
    funext k
    by_cases eq : k = 1
    · subst k; exact a.symm
    exact slot_frame _ _ eq
  rw [same] at offer
  simp [send,offer]

theorem fired (a : s 1 = some (rows x y u v)) :
    ∃ r, Dispatch x y u v r ∧ r.outer = none ∧ r.held = suspend s ∧
      r.returned = bindArray s (written x y u v) ∧ r.resumed = r.returned ∧
      ∀ o, Sequence.Allowed o → fire (Sequence.Demo.series 1) o dispatch s = some r := by
  obtain ⟨t,es,safe,pattern,slots,out,run⟩ := Inner.dispatch x y u v
  have restore := whole_root s t .unit dispatch 0 rfl
  rw [resumed s t x y u v out] at restore
  let result := bindArray s (written x y u v)
  refine ⟨⟨none,suspend s,Example.outerInput x y u v,t,result,result,es⟩,
    ⟨rfl,rfl,out,rfl,safe,pattern,slots⟩,rfl,rfl,rfl,rfl,fun o ok => ?_⟩
  have started :
      Inner.simulate ((Sequence.Demo.series 1).env Sequence.Demo.rank) o
        (Sequence.Demo.rank dispatch.id + 1) dispatch.id (Example.outerInput x y u v) =
          some (t,es) := run o ok
  simp only [fire,sent a,started,restore,bind,Option.bind_some,pure]
  rfl

theorem exited (link : Structured.Interface p) (a : s 1 = some (rows x y u v)) :
    ∃ r, Restored s r ∧ r.outer = none ∧ r.resumed = bindArray s (written x y u v) ∧
      ∀ o, Sequence.Allowed o → exitCall p o s = some r ∧ suspendedExit merged o s = some r.resumed := by
  obtain ⟨r,valid,direct,held,returned,eq,ran⟩ := fired a
  refine ⟨r,.direct a valid direct held returned eq,direct,eq.trans returned,
    fun o ok => ⟨?_,?_⟩⟩
  · simp [exitCall,link.1,link.2,ran o ok]
  have original := physical_exit linked s x y u v ok
  dsimp only at original
  have same : bindArray s (rows x y u v) = s := by
    funext k
    by_cases eq : k = 1
    · subst k; exact a.symm
    exact slot_frame _ _ eq
  rw [same] at original
  rw [original,eq,returned]

theorem staged (a : s 1 = some (rows x y u v)) (j : s 2 = some (.num .u8 n)) :
    retained s n (rows x y u v) = s ∧
    send s {loopCall with dst := none} = some (suspend s,argument n (rows x y u v)) := by
  have same : retained s n (rows x y u v) = s := by
    funext k
    by_cases eq : k = 2
    · subst k; exact j.symm
    by_cases h : k = 1
    · subst k; exact a.symm
    simp [retained,setSlot,bindArray,eq,h]
  have read := (untouched s n x y u v).2.2.1
  rw [same] at read
  exact ⟨same,by simp [send,read]⟩

theorem stepped (link : Structured.Interface p) (a : s 1 = some (rows x y u v))
    (j : s 2 = some (.num .u8 n)) (range : 0 < n ∧ n ≤ 255) :
    ∃ r, Restored s r ∧ r.outer = some (suspend s) ∧
      r.resumed = setSlot (bindArray s (written x y u v)) 5 (some (.num .u8 (n-1))) ∧
      ∀ o, Sequence.Allowed o → stepCall p o s = some r ∧ suspendedStep merged o s = some r.resumed := by
  let entry := argument n (rows x y u v)
  obtain ⟨r,valid,_,held,returned,_,ran⟩ := fired (s := entry) (x := x) (y := y) (u := u) (v := v) rfl
  obtain ⟨same,sent⟩ := staged a j
  have sub : decrement r.returned = some (.num .u8 (n-1)) := by
    have seen : r.returned 0 = some (.num .u8 n) := by rw [returned]; rfl
    have fit : (CoreVC.Scalar.num .U8).fits n := by change 0 ≤ n ∧ n ≤ 255; omega
    simp [decrement,seen,Value.num,guard,fit,range.1]
  let target := setSlot (bindArray s (written x y u v)) 5 (some (.num .u8 (n-1)))
  have finish : Mixed.finish loopCall (suspend s) r.returned (.num .u8 (n-1)) =
      some target := by
    rw [returned, whole_root _ _ _ loopCall 1 rfl]
    rfl
  let out := {r with outer := some (suspend s),resumed := target}
  have good : Dispatch x y u v out :=
    ⟨valid.empty,valid.input,valid.output,valid.writtenBack,valid.safe,valid.sites,valid.contents⟩
  refine ⟨out,.step a j range.1 range.2 good rfl held returned rfl,rfl,rfl,
    fun o ok => ⟨?_,?_⟩⟩
  · dsimp only [entry] at ran
    simp only [stepCall,link.1,link.2,bind,Option.bind_some,sent,ran _ ok,sub,finish]
    rfl
  have h := physical linked s x y u v range ok
  dsimp only at h
  rw [same] at h
  exact h

end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Traced
