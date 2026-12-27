import HostHeapContracts
import HostDepthControl

/-! A successful mixed effect fixes the next control transition even
    when the control budget admits more call frames. For a real push,
    room follows from executing Calls.call, not from an upper bound on
    static call paths. Bodyless intrinsics keep the suspended stack. -/
namespace Makoto.S1.HostReserve.VC.Depth
open Schema Raw.Full HostLive
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 5000

variable {s : VC.State} {d : VC.Change} {p : Schema.Program} {f : Func}
    {c : Raw.Config Raw.Window} {b : Raw.Budget} {obs : Machine.Obs}
    {grant : Bool} {x : Machine.Choice obs} {k : StmtKind}

private def follows (p : Schema.Program) (c : Raw.Config Raw.Window)
    (b : Raw.Budget) (d : VC.Change) : Prop :=
  ∀ k : Nat,
    Raw.step Raw.machine p {b with depth := b.depth+k} d.advice c =
      Raw.step Raw.machine p b d.advice c ∧
    (Calls.shape p d.data.calls = true →
      (Raw.step Raw.machine p b d.advice c).status = .running →
      d.result = none →
      Calls.Synced b (Raw.step Raw.machine p b d.advice c).state d.data.calls)

private theorem ordinaryStep (syn : Calls.Synced b c s.calls)
    (ok : effectAt Raw.machine Calls.engine p f s.calls c.live.stack =
      .ok ⟨d.data.calls,d.advice,d.result⟩) : follows p c b d := by
  intro k
  refine ⟨?_,fun shape running none => Calls.synced (d := ⟨d.data.calls,d.advice,d.result⟩)
    syn ⟨ok,shape,running,none⟩⟩
  cases b with
  | mk steps depth =>
    rw [Raw.step,Raw.step]
    cases top : c.live.stack with
    | nil => rfl
    | cons h tail =>
      cases h with
      | loop _ phase _ => cases phase <;> rfl
      | block w =>
        rw [Raw.dispatch,Raw.dispatch]
        cases found : Raw.machine.fetch w with
        | none => rfl
        | some pair =>
          obtain ⟨stmt,next⟩ := pair
          dsimp only [Raw.fetch]
          split
          · rfl
          split
          · rfl
          cases called : Raw.plan p d.advice stmt <;> try rfl
          rw [top,effectAt,found] at ok
          have pos := Machine.VC.Depth.callRoom (s := s.calls) (stmt := stmt)
            (d := ⟨d.data.calls,d.advice,d.result⟩) ok called
          obtain ⟨len,height,_⟩ := syn
          change s.calls.depth + 1 = depth at height
          unfold Calls.State.depth at height
          have left : c.saved.length + 1 < depth + k := by omega
          have right : c.saved.length + 1 < depth := by omega
          simp [Raw.act,Nat.not_le.mpr left,Nat.not_le.mpr right]

private theorem noPush (decl : Bridge.declarations p = true)
    (hosts : GateRaw.Drive.bodyless p = true)
    (hit : HostReserve.marked p k = true ∨ HostBox.marked p k = true ∨
      Machine.marked p k = true) :
    ∃ dst i args ghosts g, k = .Call dst (.Fn i) args ghosts ∧
      p.fns[i]? = some g ∧ g.body = none := by
  cases k <;> try simp [HostReserve.marked,HostBox.marked,Machine.marked] at hit
  rename_i dst target args ghosts
  cases target
  rename_i i
  cases idx : p.fns[i]? with
  | none => simp [idx] at hit
  | some g =>
    refine ⟨_,_,_,_,g,rfl,idx,?_⟩
    have check := List.all_eq_true.mp decl g (List.mem_of_getElem? idx)
    cases tag : g.intrinsic with
    | none => simp [idx,tag] at hit
    | some op =>
      cases op <;> simp [idx,tag] at hit
      case Heap op =>
        cases op <;> simp_all
      case Host => exact GateRaw.Drive.noBody hosts idx tag

private theorem stays {m : HostBox.Memory obs} {o : HostBox.Oracle}
    (ran : strip (HostReserve.perform o p m k) = .ok d)
    (hit : HostReserve.marked p k = true ∨ HostBox.marked p k = true ∨
      Machine.marked p k = true) :
    d.advice = {} ∧ ∃ out, d.data.calls = Machine.put m.host.calls out := by
  unfold HostReserve.perform at ran
  split at ran
  · split at ran <;> try contradiction
    cases ran; exact ⟨rfl,_,rfl⟩
  · rename_i skip
    unfold HostBox.perform at ran
    split at ran
    · split at ran <;> try contradiction
      cases ran; exact ⟨rfl,_,rfl⟩
    · rename_i skip'
      have tagged := (hit.resolve_left skip).resolve_left skip'
      rw [Machine.perform,if_pos tagged] at ran
      split at ran <;> try contradiction
      split at ran <;> try contradiction
      cases ran; exact ⟨rfl,_,rfl⟩

private theorem unmarked {m : HostBox.Memory obs} {a : X Calls.Change}
    (ok : strip (HostBox.ordinary m (Machine.ordinary m.host a)) = .ok d) :
    a = .ok ⟨d.data.calls,d.advice,d.result⟩ := by
  cases a with
  | error => contradiction
  | ok reply => cases ok; rfl

theorem control (decl : Bridge.declarations p = true) (hosts : GateRaw.Drive.bodyless p = true)
    (syn : Calls.Synced b c s.calls)
    (ran : VC.select (VC.operation Raw.machine p f s c.live.stack) grant x = .ok d) (k : Nat) :
    Raw.step Raw.machine p {b with depth := b.depth+k} d.advice c =
      Raw.step Raw.machine p b d.advice c ∧
    (Calls.shape p d.data.calls = true →
      (Raw.step Raw.machine p b d.advice c).status = .running →
      d.result = none →
      Calls.Synced b (Raw.step Raw.machine p b d.advice c).state d.data.calls) := by
  unfold VC.select VC.operation at ran
  match top : c.live.stack with
  | [] => rw [top] at ran; contradiction
  | .loop l phase first::tail =>
    apply ordinaryStep (f := f) syn _ k
    rw [top] at ran ⊢
    cases phase <;> first | exact unmarked ran | cases ran; rfl
  | .block w :: tail =>
    rw [top,effectAt] at ran
    cases found : Raw.machine.fetch w with
    | none =>
      apply ordinaryStep (f := f) syn _ k
      rw [found] at ran
      cases ran
      rw [top,effectAt,found]
      rfl
    | some pair =>
      obtain ⟨⟨kind,site,span⟩,rest⟩ := pair
      rw [found] at ran
      change strip (HostReserve.perform (fun _ => grant) p (attach s (fun _ => x)) kind) = .ok d at ran
      by_cases hit : HostReserve.marked p kind = true ∨ HostBox.marked p kind = true ∨
          Machine.marked p kind = true
      · obtain ⟨dst,i,args,ghosts,g,rfl,idx,body⟩ := noPush decl hosts hit
        obtain ⟨quiet,out,same⟩ := stays ran hit
        rw [quiet,same]
        refine ⟨?_,?_⟩
        · simp only [Raw.step,top,Raw.dispatch,found,Raw.fetch,Raw.plan,Raw.invoke,idx,body]
          split <;> rfl
        · intro _ _ _
          have frames := Calls.quietStep (p := p) (b := b) (adv := {}) top found rfl
            (by intro _ _ _ _ eq; cases eq; exact ⟨g,idx,body⟩)
            (by simp) (by simp)
          unfold Calls.Synced
          rw [frames.1,frames.2]
          exact syn
      · simp only [not_or] at hit
        rw [HostReserve.perform,if_neg hit.1,HostBox.perform,if_neg hit.2.1,
          Machine.perform,if_neg hit.2.2] at ran
        apply ordinaryStep (f := f) syn _ k
        rw [top,effectAt,found]
        exact unmarked ran

end Makoto.S1.HostReserve.VC.Depth
