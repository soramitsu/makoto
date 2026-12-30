import HostTypedForkTransfer
namespace Makoto.S1.Cooperative.Network.Typed.Fork
open Schema
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

open Raw.Full
variable {C S V E : Type} {cur : Raw.Cursor C} {p : Schema.Program} {b : Raw.Budget}
    {cfg last : Raw.Config C} {f : Func} {s t : S}
    {eng : Raw.Full.Engine S V E} {n : Nat}

variable [DecidableEq V]

/-- Intermediate caller replies are obtained from the typed effects.
    Live peers need no stuttering steps when the caller is running. -/
theorem localTrace (law : Raw.Full.Lawful eng) (localOps : Local cur eng p f)
    (path : Raw.Full.Live cur eng p f b n cfg s last t)
    (pool : Pool V) (stacks : Nat → Option (Raw.Config C)) (live : pool.stop = .live)
    (codes : Codes V) (idle : V) :
    ∃ xs : List Raw.Advice, xs.length = n ∧
      LocalSteps cur p b codes (active pool stacks cfg) (xs.map (encode idle)) ∧
      run cur p b codes (active pool stacks cfg) (xs.map (encode idle)) =
        active pool stacks last := by
  induction path with
  | here => exact ⟨[],rfl,trivial,rfl⟩
  | @more n q z m u r go later ih =>
    obtain ⟨xs,len,steps,done⟩ := ih
    obtain ⟨effect,_,status,_⟩ := go
    have ordinary := localOps q m r effect
    have quiet := (noSwitch (cfg := q) law effect).2
    have one := activeRun codes pool stacks idle live ordinary quiet rfl status
    refine ⟨r.advice::xs,by simp [len],?_,?_⟩
    · simp only [List.map_cons,LocalSteps,one]
      refine ⟨⟨q,by simp [active],ordinary,?_⟩,steps⟩
      have eq : advise (active pool stacks q).pool (encode idle r.advice) .ordinary =
          {r.advice with moreTasks := !(liveOthers (active pool stacks q).pool).isEmpty} := by
        simp only [advise,encode,switches,quiet]
      unfold event
      rw [ordinary,eq]
      change (Raw.step cur p b _ q).status = _
      rw [ordinaryStep ordinary]
      exact status
    · simp only [List.map_cons,run,List.foldl_cons,one]
      exact done

#print axioms localTrace
end Makoto.S1.Cooperative.Network.Typed.Fork
