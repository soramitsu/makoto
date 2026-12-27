def @NAME@Native (layout : Fin 3) (failed marked : Bool) (heap : Heap) (pos : W) (callee : Callee) :=
  @NATIVE@
  actual

def @NAME@Source (layout : Fin 3) (failed marked : Bool) (heap : Heap) (pos : W) (callee : Callee) :=
  @SOURCE@
  expected

theorem @NAME@Portable : @GOAL@ := by
  @SCRIPT@

theorem @NAME@Concrete (layout : Fin 3) (failed marked : Bool) (heap : Heap) (dst cap pos src n : W)
    (mapped : dst.toNat + cap.toNat < 2^64 ∧ src.toNat + n.toNat < 2^64)
    (separate : src.toNat + n.toNat ≤ dst.toNat ∨ dst.toNat + cap.toNat ≤ src.toNat) :
    let compact := @MODE@
    let reply := SpanWriter.machine heap dst cap pos src n compact
    let actual := @NAME@Native layout failed marked heap pos (invoke dst cap src n)
    let after := actual.2.2.2.2
    actual = @NAME@Source layout failed marked heap pos (invoke dst cap src n) ∧
    (failed = true → after = heap ∧ actual.1 = pos) ∧
    (failed = false →
      SpanWriter.signedPost (view heap dst cap) (view after dst cap) (view heap src n)
        pos.toNat reply.next.toNat compact reply.ok ∧
      (reply.ok = true ↔ pos.toNat + SpanRows.machineWidth compact n.toNat + n.toNat ≤ cap.toNat) ∧
      (reply.ok = false → after = heap ∧ actual.1 = pos) ∧
      (reply.ok = true → payloadBytes heap after dst pos src n compact) ∧
      ∀ a, a < dst.toNat + pos.toNat ∨ dst.toNat + reply.next.toNat ≤ a → after a = heap a) := by
  dsimp only
  have transfer : @NAME@Native layout failed marked heap pos (invoke dst cap src n) =
      @NAME@Source layout failed marked heap pos (invoke dst cap src n) :=
    @NAME@Portable layout failed marked heap pos (invoke dst cap src n)
  refine ⟨transfer, ?_, ?_⟩
  · intro sticky
    rw [transfer]
    simp [@NAME@Source, sticky]
  · intro active
    rw [transfer]
    simp only [@NAME@Source, active, Bool.false_eq_true, if_false]
    obtain ⟨post, room, refusal, _, outside⟩ :=
      SpanWriter.verified heap dst cap pos src n (@MODE@) mapped separate
    refine ⟨post, room, ?_, calleeBytes heap dst cap pos src n (@MODE@) mapped separate, outside⟩
    intro no
    exact ⟨(refusal no).2, by simp [invoke, no]⟩
