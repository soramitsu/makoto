import HostDepthControl

/-! Lift a bounded-depth run to arbitrary positive depth. A smaller
    stack may refuse at a call. A return guarantee needs a bound for
    the target as well. Both modes quantify over all host outcomes. -/
namespace Makoto.S1.HostLive.Machine.VC.Depth
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 5000

variable {s t : Calls.State} {d e : Calls.Change} {p : Schema.Program} {f g : Func}
  {c : Raw.Config Raw.Window} {i : Nat} {k : StmtKind}
  {b b' : Raw.Budget} {obs : Obs} {w : Effects.World} {n : Nat}

variable {Q : Machine.Goal Raw.Window} {limit : Bool}

def respects (Q : Machine.Goal Raw.Window) :=
  ∀ c s t w v, aligned s t → Q c s w v → Q c t w v

theorem carry (post : respects Q) (agree : agrees d e)
    (same : Raw.step Raw.machine p b' e.advice c = Raw.step Raw.machine p b d.advice c)
    (advance : (Raw.step Raw.machine p b d.advice c).status = .running →
      d.result = none → Calls.shape p d.data = true → Calls.shape p e.data = true →
      generate Raw.machine p f obs b limit Q n
        (Raw.step Raw.machine p b d.advice c).state d.data w →
      generate Raw.machine p f obs b' limit Q n
        (Raw.step Raw.machine p b d.advice c).state e.data w)
    (ok : follow Raw.machine p b limit Q (generate Raw.machine p f obs b limit Q n) c w (.ok d)) :
    follow Raw.machine p b' limit Q (generate Raw.machine p f obs b' limit Q n) c w (.ok e) := by
  simp only [follow] at ok ⊢
  rw [same,← agree.2.2]
  have shape : Calls.shape p e.data = true := by
    simpa only [Calls.shape,Calls.State.acts,agree.1.1,agree.1.2] using ok.1
  refine ⟨shape,?_⟩
  cases st : (Raw.step Raw.machine p b d.advice c).status <;> cases result : d.result <;>
    simp only [st,result] at ok <;> try exact ok.2
  · exact advance st result ok.1 shape ok.2
  · exact ⟨by simpa only [Calls.finish,agree.1.1,agree.1.2] using ok.2.1,
      post _ _ _ _ _ agree.1 ok.2.2⟩

theorem transfer (no : quiet p = true) (hosts : GateRaw.Drive.bodyless p = true)
    (steps : b'.steps = b.steps) (post : respects Q)
    (cap : Raw.Ceiling.valid Raw.machine p b.depth c)
    (target : limit = true ∨ Raw.Ceiling.valid Raw.machine p b'.depth c)
    (left : Calls.Synced b c s) (right : Calls.Synced b' c t)
    (eq : aligned s t) (proof : generate Raw.machine p f obs b limit Q n c s w) :
    generate Raw.machine p f obs b' limit Q n c t w := by
  induction n generalizing c s t w with
  | zero => exact proof
  | succ n ih =>
    rw [generate,step] at proof ⊢
    rw [sameSpent steps]
    cases used : spent Raw.machine b c <;>
      simp only [used,ite_true,Bool.false_eq_true,ite_false] at proof ⊢
    case true => exact proof
    cases tag : markedAt Raw.machine p c.live.stack <;> rw [tag] at proof
    · dsimp only at proof ⊢
      cases ok : effectAt Raw.machine Calls.engine p f s c.live.stack with
      | error why =>
        rw [ok,follow] at proof
        rw [proof.1] at ok
        exact absurd (Calls.deepest left used ok).1 (Raw.Ceiling.stepOK cap {}).1
      | ok d =>
        rw [ok] at proof
        rcases effect no eq ok with ⟨e,hit,agree⟩ | denied
        · rw [hit]
          have same := sameControl cap right steps hit
          rw [← agree.2.1] at same
          refine carry post agree (by rw [← agree.2.1]; exact same) ?_ proof
          intro st ret shape shape' next
          apply ih (Raw.Ceiling.stepOK cap d.advice).2 _
            (Calls.synced left ⟨ok,shape,st,ret⟩) _ agree.1 next
          · exact target.imp_right fun guard => by
              rw [← same]; exact (Raw.Ceiling.stepOK guard d.advice).2
          · rw [← same,agree.2.1]
            exact Calls.synced right ⟨hit,shape',by rw [← agree.2.1,same,st],
              by rw [← agree.2.2,ret]⟩
        · rw [denied,follow]
          rcases target with safe | guard
          · exact ⟨rfl,safe⟩
          exact absurd (Calls.deepest right (by rw [sameSpent steps,used]) denied).1
            (Raw.Ceiling.stepOK guard {}).1
    · rename_i op
      dsimp only at proof ⊢
      have checks : check p t op = check p s op := by
        obtain ⟨_,_,_,_⟩ := s
        obtain ⟨_,_,_,_⟩ := t
        cases eq.1
        rfl
      rw [checks]
      cases read : check p s op <;> rw [read] at proof
      · contradiction
      rename_i pair
      obtain ⟨g,a⟩ := pair
      intro out u host
      rw [← eq.1] at host
      have agree : agrees {data := put s out} {data := put t out} := by
        simp [agrees,aligned,put,eq.1,eq.2]
      obtain ⟨same,syn⟩ := hostMove hosts tag steps
      refine carry post agree same ?_ (proof out u host)
      intro _ _ _ _ next
      have right' := syn _ _ out right
      rw [same] at right'
      apply ih (Raw.Ceiling.stepOK cap {}).2 _ (syn _ _ out left) right' agree.1 next
      exact target.imp_right fun guard => by rw [← same]; exact (Raw.Ceiling.stepOK guard {}).2

#print axioms carry
#print axioms transfer
end Makoto.S1.HostLive.Machine.VC.Depth
