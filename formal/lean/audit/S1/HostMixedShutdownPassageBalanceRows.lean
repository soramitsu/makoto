import HostMixedShutdownPassageBalance

/-! Preserve ownership of each outstanding increment across
    the exact task table updates. A fresh allocation adds one
    new job. An atomic action erases just its own slot. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open Mutex.Accept.Continuous
variable {p : Schema.Program} {worker : Raw.Budget} {m : Mutex.Machine}
    {s t : Mutex.Table} {w child : Mutex.Start} {i : Nat} {xs due : List Nat}

namespace Passage.Frontier
namespace ListenerSteps
namespace Balance

theorem Pending.same (h : Pending m s due)
    (keep : ∀ i, 2 ≤ i → t.tasks.read i = s.tasks.read i) :
    Pending m t due := by
  refine ⟨h.unique,?_,?_⟩
  · intro i mem
    obtain ⟨lo,w,live⟩ := h.owns _ mem
    exact ⟨lo,w,(keep i lo).trans live⟩
  intro i lo w live
  exact h.active _ lo _ ((keep i lo).symm.trans live)

theorem Pending.spawn (h : Pending m s due) (paid : Signal.Paid p worker s xs)
    (slot : t.tasks.read s.tasks.next = some (.live 14 child))
    (keep : ∀ i, 2 ≤ i → i ≠ s.tasks.next → t.tasks.read i = s.tasks.read i)
    (job : Job m child true) : Pending m t (s.tasks.next :: due) := by
  have fresh : s.tasks.next ∉ due := by
    intro used
    obtain ⟨_,_,live⟩ := h.owns _ used
    exact Nat.lt_irrefl _ (paid.rows.active live).2.1
  refine ⟨List.nodup_cons.mpr ⟨fresh,h.unique⟩,?_,?_⟩
  · intro i mem
    rcases List.mem_cons.mp mem with rfl|old
    · exact ⟨paid.rows.cursor,_,slot⟩
    obtain ⟨lo,w,live⟩ := h.owns _ old
    exact ⟨lo,w,(keep i lo (Nat.ne_of_lt (paid.rows.active live).2.1)).trans live⟩
  intro i lo w live
  by_cases eq : i = s.tasks.next
  · subst i
    cases Option.some.inj (slot.symm.trans live)
    simpa using job
  simpa only [List.mem_cons,eq,false_or] using
    h.active i lo w ((keep i lo eq).symm.trans live)

theorem Pending.localStep (h : Pending m s due) (job : Job m w (decide (i ∈ due))) :
    Pending m (s.resume i 14 w) due := by
  refine ⟨h.unique,?_,?_⟩
  · intro a mem
    obtain ⟨lo,u,live⟩ := h.owns _ mem
    by_cases eq : a = i
    · exact ⟨lo,w,by simp [Tasks.Pool.resume,Tasks.Table.put,eq]⟩
    exact ⟨lo,u,by simp [Tasks.Pool.resume,Tasks.Table.put,eq,live]⟩
  intro a lo u live
  by_cases eq : a = i
  · subst a
    simp [Tasks.Pool.resume,Tasks.Table.put] at live
    cases live
    exact job
  exact h.active a lo u (by simpa [Tasks.Pool.resume,Tasks.Table.put,eq] using live)

theorem Pending.increment (h : Pending m s due) (job : Job m w false)
    (slots : t.tasks = (s.resume i 14 w).tasks) : Pending m t (due.erase i) := by
  refine ⟨h.unique.erase i,?_,?_⟩
  · intro a mem
    have ne : a ≠ i := by intro eq; subst a; exact h.unique.not_mem_erase mem
    obtain ⟨lo,u,live⟩ := h.owns a (List.mem_of_mem_erase mem)
    exact ⟨lo,u,by simp [slots,Tasks.Pool.resume,Tasks.Table.put,ne,live]⟩
  intro a lo u live
  by_cases eq : a = i
  · subst a
    simp [slots,Tasks.Pool.resume,Tasks.Table.put] at live
    cases live
    simpa only [h.unique.not_mem_erase,decide_false] using job
  have old := h.active a lo u (by simpa [slots,Tasks.Pool.resume,Tasks.Table.put,eq] using live)
  simpa only [List.mem_erase_of_ne eq] using old

#print axioms Pending.same
#print axioms Pending.spawn
#print axioms Pending.localStep
#print axioms Pending.increment
end Balance
end ListenerSteps
end Passage.Frontier
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
