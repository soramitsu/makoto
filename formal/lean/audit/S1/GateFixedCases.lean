import GateFixedResult

/-! Controls on complete tapes. Valid successful zero replies may repeat
    forever. Replacing one of them by 255 after any finite delay suffices,
    independently of all replies after that point. -/
namespace Makoto.S1.GateRaw.Entry.Fixed
open Schema Raw.Full HostLive
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {obs : Obs} {tape : Machine.Tape obs}

private theorem prependZero (tail : Machine.Tape obs) :
    ∃ t : Machine.Tape obs, current GateLoop.initial t = GateLoop.zeroReply ∧ Machine.tail t = tail :=
  Machine.extend (GateLive.admitted.mpr (GateLoop.zeros obs GateLive.inputs 1).1.1) tail

theorem allZeros (obs : Obs) :
    ∃ t : Machine.Tape obs, (∀ i, (t i (GateLive.site GateLoop.initial.buf)).val = GateLoop.zeroReply) ∧
      ¬ Hit t := by
  obtain ⟨first,zero,_⟩ := prependZero (errors obs)
  let t : Machine.Tape obs := fun _ => first 0
  refine ⟨t,fun _ => zero,?_⟩
  rintro ⟨rs,x,last,path,done⟩
  induction rs with
  | nil => contradiction
  | cons r rs ih =>
    obtain ⟨head,more⟩ := path
    have rfl' : r = GateLoop.zeroReply := head.trans zero
    rw [rfl'] at more done
    rw [GateLoop.run,if_neg (by change ¬ false = true; decide)] at done
    exact ih more done

theorem delayed (n : Nat) (tail : Machine.Tape obs) :
    ∃ t : Machine.Tape obs,
      samples GateLoop.initial t (List.replicate n GateLoop.zeroReply ++ [⟨0,[255]⟩]) ∧
      drop t (n+1) = tail ∧ Hit t := by
  suffices ∃ t : Machine.Tape obs,
      samples GateLoop.initial t (List.replicate n GateLoop.zeroReply ++ [⟨0,[255]⟩]) ∧
      drop t (n+1) = tail by
    obtain ⟨t,path,unused⟩ := this
    exact ⟨t,path,unused,_,_,_,path,(GateLoop.zeroThenSuccess obs GateLive.inputs n []).2⟩
  induction n with
  | zero =>
    have valid := (GateLoop.zeroThenSuccess obs GateLive.inputs 0 []).1.1
    obtain ⟨t,hit,rest⟩ := Machine.extend (GateLive.admitted.mpr valid) tail
    exact ⟨t,⟨hit.symm,trivial⟩,rest⟩
  | succ n ih =>
    obtain ⟨mid,path,last⟩ := ih
    obtain ⟨t,zero,rest⟩ := prependZero mid
    subst mid
    rw [List.replicate_succ,List.cons_append]
    exact ⟨t,⟨zero.symm,path⟩,last⟩

theorem alwaysError (obs : Obs) : ¬ Hit (errors obs) := by
  rintro ⟨rs,x,last,path,done⟩
  exact retry obs _ rs x last path done

#print axioms allZeros
#print axioms delayed
#print axioms alwaysError
end Makoto.S1.GateRaw.Entry.Fixed
