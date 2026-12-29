import HostMixedSlots

/-! A function with no requires or ensures clauses uses no
    specification interpretation in its checks. Preserve the
    operational obligations and all scheduler premises verbatim. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {input : HostReserve.VC.Input}
    {obs : Machine.Obs} {rest : Driver obs} {M N : Meaning}

theorem promised (out : f.ensures = []) (args : List Raw.Full.Value)
    (s : Store) (v : Raw.Full.Value) : @Promises N p f args s v := by
  simp [Promises,Raw.Full.Goal.Post,out]

theorem samePost (out : f.ensures = []) :
    @Rules.post M p input f = @Rules.post N p input f := by
  funext _ _ _
  exact propext ⟨fun _ => promised out _ _ _,fun _ => promised out _ _ _⟩

theorem transfer (pre : f.requires = []) (out : f.ensures = [])
    (ok : @Check obs M p input f rest true) : @Check obs N p input f rest true := by
  have eq := samePost (M := M) (N := N) (p := p) (input := input) out
  rcases ok with basic | ⟨_,answers,test,cut,n,prefixOk⟩ | ⟨order,inv,tags,goals,follows⟩
  · obtain ⟨c,t,start,witness⟩ := basic
    rw [eq] at witness
    exact Or.inl ⟨c,t,start,witness⟩
  · obtain ⟨⟨c,t,start,witness⟩,coverage,again,_⟩ := prefixOk
    rw [eq] at witness
    exact Or.inr (Or.inl ⟨rfl,answers,test,cut,n,
      ⟨⟨c,t,start,witness⟩,coverage,again,fun _ _ _ => promised out _ _ _⟩⟩)
  · obtain ⟨reqM,⟨c,t,start,witness⟩,_,localSteps,rights⟩ := goals
    rw [eq] at witness
    have req : @Requires N p f input.args :=
      ⟨reqM.2.1,fun _ mem => by simp [pre] at mem⟩
    exact Or.inr (Or.inr ⟨order,inv,tags,⟨⟨reqM.1,req⟩,⟨c,t,start,witness⟩,
      fun _ _ _ => promised out _ _ _,localSteps,rights⟩,follows⟩)

#print axioms promised
#print axioms samePost
#print axioms transfer
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
