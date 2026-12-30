import HostMixedShutdownFramePreserve
import HostMixedShutdownGuardsScanner

/-! The parser's own slot writes imply the required increasing
    sample at every taken head, independently of incoming watches. -/
namespace Makoto.S1.Raw.EchoBudget.Guards.FrameLoop
open Schema Raw.Full Raw.Full.Goal
open HostLive.StaticFlow.CellStep
open Mutex.Accept
open WorkerTurn (Mem)
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192

variable {p : Schema.Program} {g f : Func} {x y z : Tag}
    {s t : Store} {m u : Mem} {a : Advice} {b : Budget}
    {k : StmtKind} {i j n : Nat} {sp : Span} {d e : Full.Change}
    {h r : Watch} {c v : Config Block} {xs ys body : Raw.Block}
    {tail : Spine Block} {l : Loop}

open Continuous.Duration.SharedEntry (ParserEntry)
variable {w : Mutex.Start} {fd waiter : Int} {outer : EchoStart.Body} {inner : EchoHandoff.Inner}
    {parked : Positive.Suspended}

theorem original (ok : valid p = true)
    (entry : ParserEntry p b w fd waiter outer f inner body t parked) :
    At p f (erase machine parked.active.ctrl) parked.active.data.host h := by
  simp only [valid,entry.slot,Option.any_some,entry.bodyAt] at ok
  refine ⟨by rw [entry.running,entry.slot],?_,.start,?_,.start entry.arguments.2⟩
  · unfold Below
    simp only [erase,entry.stack,List.map_cons]
    exact ⟨_,_,rfl,rfl⟩
  simp only [erase,entry.control,eraseStart]
  exact .next (flow ok) .done

theorem samples (ok : valid p = true)
    (entry : ParserEntry p b w fd waiter outer f inner body t parked) :
    Samples p g b parked h := by
  intro current mem watch past actor out advice hit yes loop fresh rest top
  obtain ⟨_,_,phase,shape,facts⟩ := invariant (original ok entry) past actor
  have actual : effectAt source Continuous.eng p g mem (erase machine current).live.stack =
      .ok ⟨out,advice,none⟩ := by
    change effectAt source _ _ _ _ (current.live.stack.map (eraseCont machine)) = _
    rw [(fetching ..).1]
    exact hit
  rw [top] at shape actual
  cases shape with
  | head good _ =>
    rw [effectAt,good.flag] at actual
    obtain ⟨n,prev,more,_,here,next,read,_⟩ := observed facts actual yes
    exact ⟨prev,more,n,here,by rw [good.site,good.flag];exact read,next⟩

theorem all (ok : valid p = true) : ParserSamples p b := by
  intro meaning f g decl body x y z q w ran frame sender sp sites inner point loc ops bundle
    accepted pos waiter depth room yes a received read typedAt code fn
  dsimp only
  intro parked
  exact samples ok parked

#print axioms original
#print axioms samples
#print axioms all
end Makoto.S1.Raw.EchoBudget.Guards.FrameLoop
