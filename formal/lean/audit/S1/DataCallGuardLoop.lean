import DataCallGuardControl

/-! The comparison holds at each loop test, on entry into the body,
    at every back edge and in the continuation on a false test.
    No bound on the number of iterations is assumed. -/
namespace Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView.Guard
open Schema Goal
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable {p : Program} {sites : List Site} {i j : Nat} {s : State}
    {f : Func} {d : Change} {b : Budget} {c : Config Window}
    {k : Spine Window} {l : Loop} {q : Phase} {first : Bool}

theorem tested {o : Operand} (active : Distinct s.live.store i j) (safe : reads o = true)
    (ok : Calls.branch s o = .ok d) : Distinct d.data.live.store i j := by
  have free : moved o = [] := by cases o <;> first | rfl | contradiction
  simp only [Calls.branch,bindOk,reqOk,pureOk] at ok
  obtain ⟨_,_,_,run,rfl⟩ := ok
  obtain ⟨x,y,hx,hy,live⟩ := active
  exact ⟨x,y,(branchSame (l := i) (by simp [free]) run).2.trans hx,
    (branchSame (l := j) (by simp [free]) run).2.trans hy,live⟩

theorem turning (active : Distinct s.live.store i j) (cycle : Cycle p sites c.live.fid i j l)
    (back : Back p sites c.live.fid i j k)
    (ok : effectAt machine engine p f s (.loop l q first :: k) = .ok d) :
    let ev := phaseStep machine b d.advice c k l q
    ev.status = .running → Saved p sites f b ev.state d.data c.saved →
      InvAt p sites f b ev.state d.data := by
  cases q <;> simp only [effectAt] at ok
  case top =>
    cases ok
    simp only [phaseStep]
    split
    · intro running; contradiction
    · exact fun _ held => ⟨⟨_,cycle.2.1,active,Back.repeatLoop cycle back⟩,held⟩
  case head =>
    have distinct := tested active cycle.1 ok
    simp only [phaseStep]
    split
    · intro running; contradiction
    · split
      · exact fun _ held => ⟨⟨_,cycle.2.2,distinct,Back.repeatLoop cycle back⟩,held⟩
      · exact fun _ held => ⟨resumedBlock distinct back,held⟩
  case body =>
    cases ok
    exact fun _ held => ⟨.inr ⟨_,_,active,cycle,back⟩,held⟩

#print axioms tested
#print axioms turning
end Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView.Guard
