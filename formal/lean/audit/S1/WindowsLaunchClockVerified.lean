import WindowsLaunchClockEntry

/-! The same clock transcript decides both cursors. An incompatible
    wake is a refusal even when the typed host call returns normally. -/
namespace Makoto.S1.Cooperative.Network.Typed.LaunchTape.Timed
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {obs : HostBox.Obs} {req : HostBox.Request obs} {out : Result obs}
    {bs : List UInt8} {depth : Nat} {codes : Codes Raw.Full.Value} {p : Schema.Program}
    {rs : List Clock.Reading} {u : Clock.Meter}

def Replayed (p : Schema.Program) (req : HostBox.Request obs) (out : Result obs) :=
  ∃ rs, Clock.transcript p req out = some rs ∧ out.choices ≠ [] ∧ rs.length = out.choices.length ∧
    ∀ c seed,
      (Clock.launch Raw.machine p req c seed = none ↔ Clock.Incompatible c {} rs) ∧
      (Clock.launch Raw.source p req c seed = none ↔ Clock.Incompatible c {} rs) ∧
      ∀ u, Clock.forecast c {} rs = some u →
        Clock.launch Raw.machine p req c seed = some (Clock.trace seed u out rs) ∧
        Clock.launch Raw.source p req c seed = some (Clock.trace seed u out rs) ∧
        Exact p req c out rs u

theorem replayed (ok : HostReserve.enter p req = .success out) : Replayed p req out := by
  obtain ⟨r,read,ne,len,both⟩ := Clock.predicted ok (Clock.carried ok)
  refine ⟨r,read,ne,len,?_⟩
  intro c seed
  obtain ⟨ma,so,matchAt⟩ := both c seed
  refine ⟨ma,so,?_⟩
  intro t yes
  obtain ⟨a,b,_⟩ := matchAt t yes
  exact ⟨a,b,fromEntry ok read yes⟩

theorem verified (ok : check bs depth codes req = some (p,out,rs,u)) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧ HostReserve.entry bs req = .success out ∧
    (∃ f, p.fns[req.fid]? = some f ∧ Static.Has p false f.ret out.value) ∧
    Exact p req codes out rs u ∧
    ∀ seed, Clock.launch Raw.machine p req codes seed = some (Clock.trace seed u out rs) ∧
      Clock.launch Raw.source p req codes seed = some (Clock.trace seed u out rs) := by
  obtain ⟨scan,ran,read,yes⟩ := checked.mp ok
  obtain ⟨unique,_,_⟩ := Registry.accepted scan
  have dec : Raw.decodeAll bs = some p := by
    simp only [Registry.check,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at scan
    obtain ⟨_,decoded,_,_,rfl⟩ := scan
    exact decoded
  obtain ⟨f,idx,ty⟩ := returnedFits ran
  refine ⟨unique,by rw [HostReserve.entry,dec]; exact ran,⟨f,idx,Static.fitsHas ty⟩,
    fromEntry ran read yes,?_⟩
  obtain ⟨r,h,_,_,both⟩ := replayed ran
  cases Option.some.inj (h.symm.trans read)
  intro seed
  obtain ⟨a,b,_⟩ := (both codes seed).2.2 u yes
  exact ⟨a,b⟩

theorem checkIff (scan : Registry.check bs depth req.fid = some p) (seed : Seed) :
    (∃ out rs u, check bs depth codes req = some (p,out,rs,u)) ↔
      ∃ z, Clock.launch Raw.machine p req codes seed = some z := by
  constructor
  · rintro ⟨out,r,t,ok⟩
    exact ⟨_,((verified ok).2.2.2.2 seed).1⟩
  rintro ⟨z,yes⟩
  obtain ⟨out,ran,r,t,read,forecast,_⟩ := Clock.launchIff.mp yes
  exact ⟨out,r,t,checked.mpr ⟨scan,ran,read,forecast⟩⟩

#print axioms replayed
#print axioms verified
#print axioms checkIff
end Makoto.S1.Cooperative.Network.Typed.LaunchTape.Timed
