import IntegratedRun

/-! Complete register, memory and tag postconditions on a successful
    main stage. The recurrence applies even to destructive forward copies. -/
namespace NiuePay.IntegratedFinal
open IntegratedMemory IntegratedCursor IntegratedStage IntegratedStart IntegratedStore
     IntegratedStream IntegratedAddresses IntegratedFootprint IntegratedRegisters IntegratedRun
set_option autoImplicit false
set_option maxHeartbeats 8000000

structure Post (i : Input) (m u : World) : Prop where
  exhausted : u.regs .n = 0
  destination : u.regs .d = moved i.dst (extent i) (backwards (plan i))
  source : u.regs .s = moved i.src (extent i) (backwards (plan i) || !copy i.kind)
  flags : u.flags = (registers (prepare i)).nzcv
  sequence : u.mem = image (plan i) ⟨false,i.src.setWidth 8,(registers (prepare i)).nzcv⟩
                       (rounds i) (start i) m.mem
  frame : ∀ a, Outside i.dst (extent i) a →
      u.mem.data a = m.mem.data a ∧ u.mem.tags a = m.mem.tags a
  plain : i.kind ≠ .setg → u.mem.tags = m.mem.tags
  tags : i.kind = .setg → ∀ j < rounds i,
      u.mem.tags (plus i.dst (j*16)) = addressTag (plus i.dst (j*16))
  bytes : Ordered (plan i) (start i) (rounds i) → ∀ j < extent i,
      u.mem.data (plus i.dst j) = if copy i.kind then m.mem.data (plus i.src j)
                                 else i.src.setWidth 8

theorem completed (i : Input) (ok : Valid i) (err : Test) (fuel : Nat)
    (enough : rounds i ≤ fuel) (m u : World)
    (done : issuedRun i err fuel m = some (.returned u)) : Post i m u := by
  rw [correspondence i ok,Option.some.injEq] at done
  have ⟨n,d,s,f⟩ := finalState i ok _ _ _ _ enough _ _ (IntegratedRun.saved i m) done
  have ⟨fr,plain,g,b⟩ := IntegratedOutcome.returned i ok _ _ _ _ enough _ _ done
  rw [IntegratedOutcome.main,← mainHead i ok] at done
  have mem := result _ _ _ _ _ (good i ok) enough _ _ _ done
  exact ⟨n,d,s,f,mem,fr,plain,g,b⟩

theorem normal (i : Input) (ok : Valid i) (fuel : Nat) (enough : rounds i ≤ fuel) (m : World) :
    ∃ u, issuedRun i (fun _ _ => false) fuel m = some (.returned u) ∧ Post i m u := by
  rcases total i ok (fun _ _ => false) _ enough m with ⟨u,h⟩ | ⟨q,u,h⟩
  · exact ⟨u,h,completed i ok _ _ enough _ _ h⟩
  · obtain ⟨_,_,_,_,_,bad⟩ := (interrupted i ok _ _ enough _ _ _).mp h
    contradiction

theorem memmove (i : Input) (m u : World) (post : Post i m u) (cp : i.kind = .cpy)
    (fits : IntegratedOutcome.Fits i) (j : Nat) (hj : j < extent i) :
    u.mem.data (plus i.dst j) = m.mem.data (plus i.src j) := by
  simpa [cp,copy] using post.bytes (IntegratedOutcome.copyOrder i cp fits) j hj

theorem filled (i : Input) (m u : World) (post : Post i m u) (set : copy i.kind = false)
    (j : Nat) (hj : j < extent i) :
    u.mem.data (plus i.dst j) = i.src.setWidth 8 := by
  have ordered : Ordered (plan i) (start i) (rounds i) := by
    intro cp
    change copy i.kind = true at cp
    simp [set] at cp
  simpa [set] using post.bytes ordered j hj

theorem epilogueNoOp (i : Input) (m u : World) (post : Post i m u)
    (fuel : Nat) (err : Test) :
    runRows (fromRegs i u) ⟨false,i.src.setWidth 8,u.flags⟩ (drive err) fuel (head u) u =
      .returned u := by
  rw [evaluated]
  cases fuel <;> simp [emitted,head,post.exhausted,live,finish,perform]

#print axioms completed
#print axioms normal
#print axioms memmove
#print axioms filled
#print axioms epilogueNoOp
end NiuePay.IntegratedFinal
