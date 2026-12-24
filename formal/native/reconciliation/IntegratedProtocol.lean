import IntegratedFinal
import IntegratedMemoryGate

/-! The three stages under the pinned setup choices. A rejected setup
    or mismatched entry is represented by none. The interrupting request
    returns its visible prefix and skips the epilogue. -/
namespace NiuePay.IntegratedProtocol
open IntegratedMemory IntegratedCursor IntegratedStage IntegratedStart IntegratedStore
     IntegratedStream IntegratedRun IntegratedFinal
set_option autoImplicit false

def snapshot (u : World) : Writeback := ⟨u.regs .d,u.regs .s,u.regs .n,u.flags⟩

def finishRun (i : Input) (err : Test) (fuel : Nat) (u : World) :=
  match IntegratedMemory.resume i.kind i.optionA true (snapshot u) with
  | .start n =>
    let h := {head u with remaining := n}
    some (runRows (fromRegs i u) ⟨false,i.src.setWidth 8,u.flags⟩ (drive err) fuel h u)
  | _ => none

def stages (i : Input) (err : Test) (fuel : Nat) (m : World) :=
  (generated i).bind fun v =>
    match IntegratedMemory.resume i.kind i.optionA false v with
    | .start n =>
      let u := install m v
      let h := {head u with remaining := n}
      match runRows (fromRegs i u) ⟨false,i.src.setWidth 8,u.flags⟩ (drive err) fuel h u with
      | .returned t => finishRun i err fuel t
      | other => some other
    | _ => none

theorem prologue (i : Input) (ok : Valid i) (fuel : Nat) (m : World)
    (src : m.regs .s = i.src) :
    runRows (plan i) ⟨true,i.src.setWidth 8,(registers (prepare i)).nzcv⟩
        (drive (fun _ _ => false)) fuel (issued i 0) m =
      .returned (initial i m) ∧
    (generated i).map (install m) = some (initial i m) := by
  refine ⟨?_,by rw [writeback i ok]; rfl⟩
  rw [evaluated]
  cases fuel <;>
    simp [emitted,live,issued,finish,nominal] <;> simpa [issued] using prologueStores i m src

theorem epilogue (i : Input) (err : Test) (fuel : Nat) (m u : World) (post : Post i m u) :
    finishRun i err fuel u = some (.returned u) := by
  have st : (snapshot u).size = 0 := post.exhausted
  have same : {head u with remaining := 0} = head u := by
    simp [head,post.exhausted]
  rw [finishRun,(resumeEnd _ _ _).mpr st]
  simp only [same,epilogueNoOp _ _ _ post]

theorem projection (i : Input) (err : Test) (fuel : Nat) (enough : rounds i ≤ fuel) (m : World) :
    stages i err fuel m = issuedRun i err fuel m := by
  by_cases ok : Valid i
  · rcases total i ok err fuel enough m with ⟨u,h⟩ | ⟨q,u,h⟩
    · have post := completed i ok _ _ enough _ _ h
      rw [h]
      simp only [stages,writeback i ok,Option.bind_some,resumeMain i ok _ (writeback i ok)]
      simp only [issuedRun,writeback i ok,Option.map_some,Option.some.injEq] at h
      simp only [head,install,registers] at h ⊢
      rw [h]
      exact epilogue _ _ _ _ _ post
    · rw [h]
      simp only [stages,writeback i ok,Option.bind_some,resumeMain i ok _ (writeback i ok)]
      simp only [issuedRun,writeback i ok,Option.map_some,Option.some.injEq] at h
      simp only [head,install,registers] at h ⊢
      rw [h]
  · simp [stages,issuedRun,(rejected i).mpr ok]

theorem delivery (i : Input) (err : Test) (fuel : Nat) (enough : rounds i ≤ fuel) (m : World) :
    (stages i err fuel m = none ↔ ¬ Valid i) ∧
    (Valid i →
      (∃ u, stages i err fuel m = some (.returned u) ∧ Post i m u) ∨
      ∃ q u, stages i err fuel m = some (.raised q u) ∧
        ∃ before rest : List Request,
          (logical (plan i) ⟨false,i.src.setWidth 8,(initial i m).flags⟩ (rounds i) (start i)).1 =
            before ++ q::rest ∧
          perform (drive err) before (initial i m) = .returned u ∧
          before.foldl execute (initial i m) = u ∧ err q u = true) := by
  rw [projection _ _ _ enough]
  refine ⟨refused _ _ _ _,fun ok => ?_⟩
  rcases total i ok err fuel enough m with ⟨u,h⟩ | ⟨q,u,h⟩
  · exact .inl ⟨u,h,completed i ok _ _ enough _ _ h⟩
  · exact .inr ⟨q,u,h,(interrupted i ok _ _ enough _ _ _).mp h⟩

theorem success (i : Input) (ok : Valid i) (m : World) :
    ∃ u, stages i (fun _ _ => false) (rounds i) m = some (.returned u) ∧ Post i m u := by
  rw [projection _ _ _ (Nat.le_refl _)]
  exact normal i ok _ (Nat.le_refl _) m

#print axioms prologue
#print axioms epilogue
#print axioms projection
#print axioms delivery
#print axioms success
end NiuePay.IntegratedProtocol
