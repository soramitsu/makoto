import HostEchoReserve
import EchoStatsTestRun

/-! The constructor, counter update and regression test already execute
    under the host machine. Preserve their source promises on the lifted
    allocation machine, including every early resource refusal. -/
namespace Makoto.S1.HostLive.StaticFlow.EchoReserve
open Schema Raw Full Goal
set_option autoImplicit false
set_option maxHeartbeats 2500000

variable [Meaning] {p : Schema.Program}

theorem constructorSlot (proof : StatsRun.Bundle p) : Uniform p 15 := by
  obtain ⟨f,idx,params,run⟩ := proof.constructorRun
  intro g slot args good _
  cases Option.some.inj (idx.symm.trans slot)
  have empty : args = [] := List.length_eq_zero_iff.mp (good.count.trans (by rw [params]; rfl))
  subst args
  refine ⟨1,3,fun input obs w b depth limit fuel time => ?_⟩
  have done := run input obs w b depth limit fuel (by
    intro low
    obtain ⟨_,steps,long⟩ := time low
    exact ⟨steps,by omega⟩)
  apply Wrapper.consequence idx done
  exact fun _ _ _ _ h => h.2.1

theorem updateSlot (proof : StatsRun.Bundle p) : Uniform p 16 := by
  obtain ⟨f,rows,idx,_,_,run⟩ := proof.updateRun
  intro g slot args good _
  cases Option.some.inj (idx.symm.trans slot)
  refine ⟨1,24,fun input obs w b depth limit fuel time => ?_⟩
  have done := run.2 args good input obs w b depth limit fuel (by
    intro low
    obtain ⟨_,steps,long⟩ := time low
    exact ⟨steps,by omega⟩)
  apply Wrapper.consequence idx done
  exact fun _ _ _ _ h => h.1.2.1

theorem regression {f : Func} {rows : EchoStats.Rows} {log : LocalReplay.Trace}
    {c : Config Window} {t : Store} (proof : StatsTest.Evidence p f rows log c t) :
    Uniform p 18 := by
  intro g slot args good _
  cases Option.some.inj (proof.checked.fn.symm.trans slot)
  have decl := proof.table
  simp only [StatsTest.declaration,Bool.and_eq_true,List.isEmpty_iff] at decl
  have params : f.params = [] := by simp_all
  have empty : args = [] := List.length_eq_zero_iff.mp (good.count.trans (by rw [params]; rfl))
  subst args
  refine ⟨2,94,fun input obs w b depth limit fuel time => ?_⟩
  have done := StatsTest.satisfies proof input obs w b depth limit fuel (by
    intro low
    obtain ⟨room,steps,long⟩ := time low
    exact ⟨room,steps,by omega⟩)
  apply Wrapper.consequence proof.checked.fn done
  exact fun _ _ _ _ h => h.2.2.2.2

theorem stats (ok : StatsTest.verify p = true) :
    Uniform p 15 ∧ Uniform p 16 ∧ Uniform p 18 := by
  obtain ⟨_,_,_,_,_,proof⟩ := StatsTest.verified ok
  exact ⟨constructorSlot proof.other,updateSlot proof.other,regression proof⟩

end Makoto.S1.HostLive.StaticFlow.EchoReserve
