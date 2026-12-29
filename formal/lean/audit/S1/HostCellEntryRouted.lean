import HostCellEntryMixed

/-! On each accepted listener transcript the combined entry routes an
    ordinary return, a limit, or the exact first scheduler state.
    Neither a listener failure nor a short run is a constructor. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {obs : Machine.Obs} {b : Raw.Budget}
    {a : HostBox.Request obs} {o : Heap.Oracle} {q : Node obs} {n k : Nat}
    {c : Raw.Config Raw.Window} {s : HostBox.Memory obs} {bs : List UInt8} {t : Store}

variable {u : Raw.Budget} {z : Raw.Config Raw.Window} {v : HostBox.Memory obs}
    {m : Nat}

namespace Dispatch

variable {stack : Raw.Spine Raw.Window} {out : Transcript.Run obs} {d : HostBox.Change obs}
    {hit : Option (Node obs)}

open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Transcript (Report trial adjust listen turns allowance view finishAt agrees)

variable {fd : Int} {r : Report emptyObs}

theorem routed (ok : listen bs fd = some (p,r)) :
    ∀ rs, agrees rs r.log → ∀ o i n m,
    ∃ f c t, Boot p (trial fd) f c t ∧
      let a := recap (adjust (trial fd) rs o i n) m
      let last := finishAt r rs i (HostBox.start a f t).stock
      if turns fd ≤ n ∧ allowance fd ≤ m then
        if fd < 0 then
          ∃ answer, read bs a = .ordinary (.success answer) ∧
            answer.state = r.ctrl ∧ answer.memory = last ∧ answer.value = number 1 .U8
        else read bs a = .handoff ⟨r.ctrl,last,fun _ => none⟩
      else ∃ j ticks, read bs a = .ordinary (.rejected .limit j ticks) := by
  intro rs same o i n m
  obtain ⟨f,c,t,boot,h⟩ := (Transcript.startup ok).2.2 rs same o i n m
  refine ⟨f,c,t,boot,?_⟩
  have parsed := (Transcript.reviewed ok).decoded
  simp only [Transcript.read,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Prod.mk.injEq] at parsed
  obtain ⟨prog,dec,report,_,hp,hx⟩ := parsed
  subst prog report
  rw [EchoLock.decodeExact] at dec
  dsimp only at h ⊢
  simp only [splitRead dec]
  split at h
  · rename_i enough
    rw [if_pos enough]
    split at h
    · rename_i fail
      rw [if_pos fail,h.1]
      have ret := h.2
      cases res : HostReserve.entry bs (recap (adjust (trial fd) rs o i n) m) with
      | rejected => rw [res] at ret; contradiction
      | success answer =>
        rw [res] at ret
        have hval := Option.some.inj (show some (answer.state,answer.memory,answer.value) =
            some (r.ctrl,finishAt r rs i (HostBox.start
              (recap (adjust (trial fd) rs o i n) m) f t).stock,number 1 .U8) from ret)
        simp only [Prod.mk.injEq] at hval
        exact ⟨answer,rfl,hval⟩
    · rename_i good
      rw [if_neg good,h.1]
      rfl
  · rename_i short
    rw [if_neg short]
    obtain ⟨miss,j,ticks,limit⟩ := h
    rw [miss,limit]
    exact ⟨_,_,rfl⟩

#print axioms routed

end Dispatch

end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry
