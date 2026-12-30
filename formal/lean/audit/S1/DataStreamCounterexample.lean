import DataStreamFallback

/-! A real EOF result contradicts every generated table which promises
    a byte on that path. The example removes only the final default. -/
namespace Makoto.S1.Raw.Full.Calls.Series.Control
open Schema Goal HostLive
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage (Drivers)
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText Ukehi
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5100000

open Demo

theorem refutes {p : Schema.Program} {f : Func} {i : Nat} {code : Block}
    {b : Budget} {n : Nat} {input : Oracle} [Meaning]
    (index : p.fns[i]? = some f) (body : f.body = some code)
    (args : f.params = []) (pre : f.requires = []) (ret : f.ret = byteType)
    (claim : f.ensures.any present = true)
    (counter : leaked (Calls.enter p i [] b n input) = true) :
    ¬ Goal.Package.Correct p := by
  intro correct
  have adm : Static.Admissible p f [] := by constructor <;> simp [args]
  have req : Requires p f [] := by simp [Requires,Within,pre]
  rcases (correct i f code [] input index body adm req).1 b n with
    ⟨out,hit,post,safe⟩|⟨site,ticks,cut⟩
  · obtain ⟨z,_,_,shape⟩ := supplied index ret claim post safe
    rw [hit,leaked,shape] at counter
    contradiction
  · rw [cut] at counter
    contradiction

theorem refused : ∃ t,
    inspect (bytes (readerTree 1 false)) = some (readerTree 1 false,t) ∧
    (published t).map proves = [true,false] ∧
    verify (bytes (readerTree 1 false)) = none ∧
    ¬ Generated.AllGoals (readerTree 1 false) t := by
  obtain ⟨t,run,map⟩ := responses missingDefault
  refine ⟨t,run,map,?_,?_⟩
  · have missed : (published t).all proves = false := by
      obtain ⟨x,mem,hit⟩ := List.mem_map.mp (show false ∈ (published t).map proves by simp [map])
      cases all : (published t).all proves
      · rfl
      · have yes := List.all_eq_true.mp all x mem
        rw [hit] at yes
        exact (Bool.false_ne_true yes).elim
    rw [verify,run]
    simp [missed,guard,-List.all_eq_true]
  intro goals
  obtain ⟨_,_,gen,checks,_⟩ := read run
  obtain ⟨m,eqs⟩ := (Generated.table gen checks).1
  letI : Meaning := m
  have correct := ((packets run goals).1 m eqs).1
  let f := { reader 2 [] 0 with
    body := some (testByte 0 0 [ret 3 0])
    ensures := [⟨Source.alwaysSome,.SpecFile,location⟩] }
  have index : (readerTree 1 false).fns[1]? = some f := by cbv
  have no := refutes (f := f) (code := testByte 0 0 [ret 3 0]) index rfl rfl rfl rfl
    (by cbv) escaped
  exact no correct

#print axioms refutes
#print axioms refused
end Makoto.S1.Raw.Full.Calls.Series.Control
