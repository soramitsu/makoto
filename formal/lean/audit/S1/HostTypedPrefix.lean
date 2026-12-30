import HostTypedRun
namespace Makoto.S1.Cooperative.Network.Typed
open Schema
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable {C S U E V : Type} {cur : Raw.Cursor C} {p : Program} {f : Func}
    {b : Raw.Budget} {eng : Raw.Full.Engine S U E} {cfg : Raw.Config C}
    {s : S} {d : Raw.Full.Reply S U} {n : Nat}

variable [DecidableEq U] {z : Raw.Config C} {t : S} {why : E} {site ticks : Nat}

/-- Every reached prefix, including the prefix of a failed typed
    execution, has a schedule. A continuing step sends no value. -/
theorem live (law : Raw.Full.Lawful eng) (localOps : Local cur eng p f)
    (path : Raw.Full.Live cur eng p f b n cfg s z t) (codes : Codes U) (seed : Seed) (idle : U) :
    ∃ xs : List Raw.Advice, xs.length = n ∧
      run cur p b codes (solo seed cfg) (xs.map (encode idle)) = solo seed z := by
  induction path with
  | here => exact ⟨[],rfl,rfl⟩
  | @more n q last m after r go later ih =>
    obtain ⟨xs,len,same⟩ := ih
    obtain ⟨effect,_,status,_⟩ := go
    obtain ⟨alone,quiet⟩ := noSwitch (cfg := q) law effect
    have one := running (cur := cur) (b := b) codes seed idle
      (localOps q m r effect) alone quiet rfl status
    refine ⟨r.advice::xs,by simp [len],?_⟩
    simp only [List.map_cons,run,List.foldl_cons,one]
    exact same

theorem failure (law : Raw.Full.Lawful eng) (localOps : Local cur eng p f)
    (bad : Raw.Full.drive cur eng p f b n cfg s = .rejected why site ticks)
    (codes : Codes U) (seed : Seed) (idle : U) :
    ∃ xs : List Raw.Advice, ∃ q m, xs.length ≤ n ∧
      Raw.Full.Live cur eng p f b xs.length cfg s q m ∧
      run cur p b codes (solo seed cfg) (xs.map (encode idle)) = solo seed q ∧
      Raw.Full.Stops cur eng p f b (n-xs.length) q m why site ticks := by
  obtain ⟨k,q,m,le,path,stops⟩ := Raw.Full.locateFailure bad
  obtain ⟨xs,len,ran⟩ := live law localOps path codes seed idle
  exact ⟨xs,q,m,len.symm ▸ le,len.symm ▸ path,ran,len.symm ▸ stops⟩

theorem contract {I : Raw.Config C → S → Prop} {Q : U → S → Prop}
    (law : Raw.Full.Lawful eng) (localOps : Local cur eng p f)
    (proof : Raw.Full.Rule cur eng p f b I Q) (init : I cfg s)
    (unique : (eng.books s).Nodup) (enough : Raw.rank b cfg < n) :
    ∃ out, Raw.Full.drive cur eng p f b n cfg s = .success out ∧ Q out.value out.memory ∧
      Raw.Full.Correct cur eng p f b cfg s out ∧
      ∀ codes seed idle, PlaybackOf cur eng p f b n codes seed idle cfg s out := by
  obtain ⟨out,ran,post,safe⟩ := Raw.Full.contract law proof init unique enough
  exact ⟨out,ran,post,safe,playback law localOps ran⟩

#print axioms live
#print axioms failure
#print axioms contract
end Makoto.S1.Cooperative.Network.Typed
