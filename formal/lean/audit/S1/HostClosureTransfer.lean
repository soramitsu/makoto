import HostSpawnEntry
import EchoSpawnFrames

/-! A checked closure has the same parameter types as its callee. Relay
    therefore preserves the argument contract for the erased carriers,
    while the execution continues to use the real handles. -/
namespace Makoto.S1.HostLive.Closure
open Raw.Full Raw.Full.Goal Raw.Full.ThreadQuestions
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

variable {p : Schema.Program} {f g : Schema.Func} {ts : List Schema.Ty}

theorem parameterTypes (ok : parameters f ts = true) :
    f.requires = [] ∧ f.params.length = ts.length ∧
    ∀ (i : Nat) t, ts[i]? = some t → ∃ d : Schema.LocalDecl, f.locals[i]? = some d ∧ d.ty = t := by
  simp [parameters] at ok
  obtain ⟨⟨⟨_,nil⟩,arity⟩,params⟩ := ok
  refine ⟨nil,arity,fun i t atTy => ?_⟩
  have spec := (params t i (List.mem_zipIdx_iff_getElem?.mpr atTy)).2
  cases here : f.locals[i]? with
  | none => simp [here] at spec
  | some d =>
    simp [here] at spec
    exact ⟨d,rfl,spec.2⟩

theorem transfer [Meaning] {xs : List S1.Value} (ok : contract f g ts = true)
    (input : Static.Admissible p (erase p f) (xs.map HostSpawn.Decoded.project)) :
    Static.Admissible p (erase p g) (xs.map HostSpawn.Decoded.project) ∧
    Requires p (erase p g) (xs.map HostSpawn.Decoded.project) := by
  simp only [contract,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨left,right⟩,_⟩,_⟩,_⟩,_⟩ := ok
  obtain ⟨_,arity,src⟩ := parameterTypes left
  obtain ⟨nil,arity',dst⟩ := parameterTypes right
  have size : (xs.map HostSpawn.Decoded.project).length = ts.length :=
    input.count.trans arity
  refine ⟨⟨size.trans arity'.symm,?_,input.live,input.distinct⟩,?_,?_⟩
  · intro i v d slot loc
    have lt : i < ts.length := size ▸ (List.getElem?_eq_some_iff.mp slot).choose
    have idx := List.getElem?_eq_getElem lt
    obtain ⟨a,first,ta⟩ := src i _ idx
    obtain ⟨b,second,tb⟩ := dst i _ idx
    simp only [erase,List.getElem?_map,second,Option.map_some,Option.some.injEq] at loc
    subst d
    have r := input.typed i v {a with ty := carrier p a.ty} slot (by simp [erase,first])
    simpa [ta,tb] using r
  · intro i v d t slot _ _
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp (List.mem_of_getElem? slot)
    simp [(HostSpawn.Decoded.bare x).2.2]
  · simp [erase,nil]

end Makoto.S1.HostLive.Closure
