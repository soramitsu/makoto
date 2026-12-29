import HostMixedRuleOne

/-! Erase the host and pair labels without assuming any generated
    claim is true. On the checked service fragment every claim is
    printed and the local call-law list is empty. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
open Ukehi

variable {p : Schema.Program} {t : Packet} {rs : List Ukehi.Row}

theorem generated (gen : generate p = some t)
    (tagged : (bodies p).mapM (decorate p) = some rs) :
    (stream p t rs).map Prod.snd = claims t := by
  simp only [generate,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at gen
  obtain ⟨_,fs,_,ss,_,_,_,es,rfl⟩ := gen
  have agree := Option.some.inj (fs.symm.trans (erased tagged))
  unfold stream claims
  rw [List.map_append,List.map_append,emitClaims _ (by simp [(indexed ss).size]),
    emitClaims _ (by simp [owners,(indexed tagged).size]),emitClaims _ (by simp [(indexed es).size])]
  simp [agree,List.flatMap_map,Function.comp_def,draft,Ukehi.outcome,strip]

theorem noLaws (ok : Ukehi.supported p t = true) : extra t = [] := by
  simp only [Ukehi.supported,Bool.and_eq_true,List.all_eq_true] at ok
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro g mem
  obtain ⟨here,law⟩ := List.mem_filter.mp mem
  obtain ⟨r,atR,atG⟩ := List.mem_flatMap.mp here
  have absent : (!internal g) = true := ok.2 r atR g atG
  simp [law] at absent

theorem emitted (ok : Ukehi.supported p t = true) : published t = claims t := by
  simp only [Ukehi.supported,Bool.and_eq_true,List.all_eq_true,List.isEmpty_iff] at ok
  have same : (t.functions.flatMap fun r => (publicBody r).map Claim.obligation) =
      (t.functions.flatMap fun r => r.2.map Claim.obligation) := by
    rw [List.flatMap_def,List.flatMap_def]
    apply congrArg List.flatten
    apply List.map_congr_left
    intro r mem
    have exactRow : publicBody r = r.2 := List.filter_eq_self.mpr (ok.2 r mem)
    rw [exactRow]
  simp [published,claims,same,ok.1.2]

#print axioms generated
#print axioms noLaws
#print axioms emitted
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding
