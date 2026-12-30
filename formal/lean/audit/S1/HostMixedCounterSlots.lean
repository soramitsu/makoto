import HostMixedCounterReady

/-! The counter takes a constant, so the frame still carries the
    same ordinary locals after the second publication. Verify each
    destination needed by the grant arm on this concrete state. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter
open Offset.Alone
variable {p : Schema.Program} {obs : Machine.Obs} {g : Schema.Func}
    {req : HostBox.Request obs} {r : Sample obs} {x : Second obs}
    {q : Plan} {addr : Int} {cap : Nat} {y : Trial obs} {j : Constructor.Request}

    {w : Schema.Func} {b : Raw.Budget}

theorem occupied (h : Context p req r x q addr cap) (shape : Layout p r x q g w)
    (filled : Filled p r x y) (mk : make p req.budget (node req r x q addr y) = some j)
    (which : j.atSite = Decision.instruction) :
    let u := output p req (start p req r x q addr y j)
    OptionStep.Loaded p u ∧ hole u 16 = true ∧ hole u 15 = true ∧ hole u 17 = true := by
  intro u
  have one := loaded h shape.options filled mk
  have blank (i : Nat) (lo : 15 ≤ i) (hi : i ≤ 17) : hole u i = true := by
    have clean : (store u).locals[i]? = some empty := clear h mk i (by omega) hi
    have unused : u.aux i = none := by
      simp only [u,output,start,yes,CellStep.installed,optionSlot,publishedAt,Constructor.result,
        published,registered,which,Decision.instruction,request,instruction,Constructor.Echo.mu,
        Constructor.Echo.word,setSlot,node]
      simp [show i ≠ 8 by omega,show i ≠ 9 by omega,show i ≠ 12 by omega,show i ≠ 13 by omega,
        show i ≠ 14 by omega]
    simp [hole,clean,unused]
  exact ⟨⟨one.source,one.fid,one.clear,one.shape⟩,blank 16 (by decide) (by decide),
    blank 15 (by decide) (by decide),blank 17 (by decide) (by decide)⟩

#print axioms occupied
end Reader.Limit.Decision.FirstWrap.Counter
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
