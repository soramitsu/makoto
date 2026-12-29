import EchoTurnExit

/-! Execute all guards from any reachable receive state. Each positive
    input contributes exactly one publication, even after a short send.
    At the end the close instructions consume the next host reply. -/
namespace Makoto.S1.HostLive.StaticFlow.Worker.Turn
open Schema Raw Full Goal
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {s t mid : Store} {m : Calls.State} {obs : Machine.Obs}
    {fd parent : Int} {n u fuel : Nat} {xs : List Int} {b : Budget} {base : Meaning}
    {w z : IOState obs} {out : EchoBuffer.Result (IOState obs)}

inductive Route (p : Schema.Program) (d : Code) (m : Calls.State) (fd parent : Int) (base : Meaning)
    (b : Budget) (fuel : Nat) {obs : Machine.Obs} :
    Nat → Store → IOState obs → List Int → Nat → List Record → Store → IOState obs → Prop where
  | limit {s w xs u : _} : Test p m s w 1000000 →
      Route p d m fd parent base b fuel 1000000 s w xs u [] (EchoStart.guarded s 1000000) w
  | full {s xs n : _} {w : IOState obs} : n < 1000000 → Test p m s w n →
      EchoReceive.Trace p (EchoStart.roundOps d.body.loop.breakSpan 4096 ++ [(9,.Break 0,({} : Advice))])
        ⟨Machine.put m (EchoStart.guarded s n),w.world,w.tape⟩
        ⟨Machine.put m (EchoStart.tested s 4096 n),w.world,w.tape⟩ →
      Route p d m fd parent base b fuel n s w xs 4096 [] (EchoStart.tested s 4096 n) w
  | closed {s t xs u n : _} {w : IOState obs} : n < 1000000 → Test p m s w n →
      (reply w fd xs u).status ≤ 0 →
      EchoReceive.Trace p (EchoStart.roundOps d.body.loop.breakSpan u ++ EchoReceive.path d.span true)
        ⟨Machine.put m (EchoStart.guarded s n),w.world,w.tape⟩
        ⟨Machine.put m t,(after w fd xs u).world,(after w fd xs u).tape⟩ →
      Route p d m fd parent base b fuel n s w xs u [] t (after w fd xs u)
  | stop {s t mid xs u w n : _} {out : EchoBuffer.Result (IOState obs)} :
      n < 1000000 → Test p m s w n →
      Cycle d p m fd parent base b fuel s n w xs u out t mid → out.stop = true →
      Branch p d m mid out.world out.stop →
      Route p d m fd parent base b fuel n s w xs u [record w fd xs u out] mid out.world
  | more {s t mid xs u w n rs last z : _} {out : EchoBuffer.Result (IOState obs)} :
      n < 1000000 → Test p m s w n →
      Cycle d p m fd parent base b fuel s n w xs u out t mid → out.stop = false →
      Branch p d m mid out.world out.stop →
      Route p d m fd parent base b fuel (n+1) mid out.world out.buffer out.used rs last z →
      Route p d m fd parent base b fuel n s w xs u (record w fd xs u out :: rs) last z

variable {d : Code} {rs : List Record} {left : Nat}

theorem Site.test (site : Site p d) (active : m.live.fid = 7) (views : m.live.views = [])
    (ready : Ready d s fd parent xs u n) (w : IOState obs) : Test p m s w n := by
  obtain ⟨a,b,_⟩ := EchoStart.head (w := w.world) (rs := w.tape) (site.bridge.caller active views) ready.round
  exact ⟨a,b⟩

theorem Site.follow (site : Site p d) (active : m.live.fid = 7) (views : m.live.views = [])
    (room : 0 < m.room)
    (run : Network p fd m.input (Writes p d.sender fd base obs m.input b fuel) left w xs u rs z)
    (ready : Ready d s fd parent xs u n) (rank : n + left = 1000000) :
    ∃ last, Route p d m fd parent base b fuel n s w xs u rs last z ∧ Finish p d m fd parent last z := by
  have who := site.bridge.caller active views
  induction run generalizing n s with
  | @limit w xs u =>
    have eq : n = 1000000 := by omega
    subst n
    have close := EchoHandoff.Closing.guarded ready.round.toFree ready.vacant (site.ticket ready.types).2 1000000
    exact ⟨_,.limit (site.test active views ready w),site.finish active views (ready.leave close) w⟩
  | @filled left w xs =>
    have next : n < 1000000 := by omega
    have close := EchoHandoff.Closing.tested ready.round.toFree ready.vacant (site.ticket ready.types).2 4096 n
    have steps := (EchoStart.filledBreak (w := w.world) (rs := w.tape) who
      site.bridge.worker.writable ready.round next d.body.loop.breakSpan).1
    exact ⟨_,.full next (site.test active views ready w) steps,site.finish active views (ready.leave close) w⟩
  | @closed left w xs u space no =>
    have next : n < 1000000 := by omega
    obtain ⟨_,_,t,steps,_,close⟩ := site.bridge.nonpositive active views ready.round ready.vacant
      (site.ticket ready.types).2 next space w.world w.tape no
    exact ⟨_,.closed next (site.test active views ready w) no steps,
      site.finish active views (ready.leave close) _⟩
  | @stop left w xs u out space batch stop =>
    have next : n < 1000000 := by omega
    obtain ⟨t,mid,cycle⟩ := site.cycle active views room ready next space batch
    exact ⟨_,.stop next (site.test active views ready w) cycle stop (cycle.branch who),
      site.finish active views (cycle.ready.live site) _⟩
  | @more left w xs u out rs z space batch more _ ih =>
    have next : n < 1000000 := by omega
    obtain ⟨t,mid,cycle⟩ := site.cycle active views room ready next space batch
    obtain ⟨last,tail,close⟩ := ih cycle.ready (by omega)
    exact ⟨_,.more next (site.test active views ready w) cycle more (cycle.branch who) tail,close⟩

#print axioms Site.follow
end Makoto.S1.HostLive.StaticFlow.Worker.Turn
