import HostPrefixBytes

/-! Execute from the canonical input bytes. Ordinary entry, argument
    checks and initialization are prerequisites of the driver itself. -/
namespace Makoto.S1.HostPrefix
open Schema Raw.Full HostLive
set_option autoImplicit false
set_option maxHeartbeats 3000000

variable {p : Schema.Program} {f g : Func} {key message domain out : Host.Bytes}
  {obs : Machine.Obs}

def run (p : Schema.Program) (args : List Raw.Full.Value) (w : Effects.World)
    (rs : Machine.Tape obs) : Option (Machine.Result Raw.Window obs) := do
  let f ← p.fns[7]?
  let s ← Calls.prepare p f args
  let c ← Raw.beginAt Raw.machine p 7
  let m := Calls.boot f 7 s budget
  guard (Calls.shape p m)
  return drive Raw.machine (Machine.engine obs) p f budget 2 c ⟨m,w,rs⟩

theorem window (h : Signature p f g) (ok : Legal key message domain out)
    (w : Effects.World) (rs : Machine.Tape obs) :
    ∃ c ans, Raw.beginAt Raw.machine p 7 = some c ∧
      run p (values key message domain out) w rs = some (.success ans) ∧
      Ensures key message domain out w (Raw.erase Raw.machine ans.state)
        ans.memory.calls ans.memory.world ans.value ∧
      Raw.Full.Correct Raw.machine (Machine.engine obs) p f budget c
        ⟨frame key message domain out budget,w,rs⟩ ans := by
  obtain ⟨outcome,success,post,_⟩ := correct h ok w rs
  obtain ⟨c,start,erase⟩ := Option.map_eq_some_iff.mp
    ((Raw.initial Raw.machine p 7).trans (beginAt h Raw.source))
  change Raw.erase Raw.machine c = first at erase
  rw [← erase,← simulates] at success
  cases ran : drive Raw.machine (Machine.engine obs) p f budget 2 c
      ⟨frame key message domain out budget,w,rs⟩ with
  | rejected => rw [ran] at success; contradiction
  | success ans =>
    rw [ran] at success
    cases success
    refine ⟨c,ans,start,?_,post,Machine.correct (by rw [emptyBooks]; exact .nil) ran⟩
    simp [run,h.caller,entry h ok,start,boot h,shaped h ok,ran,guard]

/-- Every successful recognition identifies a unique canonical program
    and an actual bounded execution satisfying the prefix guarantee. -/
theorem fromBytes {bs : List UInt8} (tested : verify bs = true) :
    ∃ p f g, Raw.Represents bs p ∧ Signature p f g ∧
    ∀ key message domain out, Legal key message domain out →
    ∀ (obs : Machine.Obs) (w : Effects.World) (rs : Machine.Tape obs),
    ∃ c ans, Raw.beginAt Raw.machine p 7 = some c ∧
      run p (values key message domain out) w rs = some (.success ans) ∧
      Ensures key message domain out w (Raw.erase Raw.machine ans.state)
        ans.memory.calls ans.memory.world ans.value ∧
      Raw.Full.Correct Raw.machine (Machine.engine obs) p f budget c
        ⟨frame key message domain out budget,w,rs⟩ ans := by
  obtain ⟨p,f,g,_,rep,h⟩ := verified tested
  exact ⟨p,f,g,rep,h,fun _ _ _ _ ok _ w rs => window h ok w rs⟩

end Makoto.S1.HostPrefix
