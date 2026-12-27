import HostDepthCall
import GateDrivePlain

/-! Match data and control at a successful call. Host declarations
    advance control without allocating another activation. -/
namespace Makoto.S1.HostLive.Machine.VC.Depth
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 5000

variable {s t : Calls.State} {d e : Calls.Change} {p : Schema.Program} {f g : Func}
  {c : Raw.Config Raw.Window} {i : Nat} {k : StmtKind}
  {b b' : Raw.Budget} {obs : Obs} {w : Effects.World} {n : Nat}

theorem callRoom {stmt : Stmt} {fid : Nat} {lock fold : Bool} {code : Raw.Block}
    (ran : Calls.perform p s stmt.kind = .ok d)
    (call : Raw.plan p d.advice stmt = .call fid lock fold code) : 0 < s.room := by
  obtain ⟨kind,site,span⟩ := stmt
  change Calls.perform p s kind = .ok d at ran
  cases kind <;> simp only [Raw.plan] at call
  case WithLock =>
    simp only [Calls.perform,bindOk,Calls.inside,Raw.Full.perform] at ran
    obtain ⟨_,_,_,_,_,no,_⟩ := ran
    contradiction
  case Call dst callee args ghosts =>
    cases callee
    rcases Calls.stackMoves ran with ⟨_,_,_,_,_,_,_,_,_,_,pos,_⟩ |
      ⟨_,_,_,_,_,eq,idx,body,_⟩ | ⟨_,eq,_⟩ | ⟨no,_⟩
    · exact pos
    · cases eq
      simp only [Raw.invoke,idx,body] at call
      (repeat' split at call) <;> contradiction
    · contradiction
    · exact absurd rfl (no _ _ _ _)
  all_goals try simp only [Raw.atom] at call
  all_goals (repeat' split at call) <;> contradiction

theorem sameControl (cap : Raw.Ceiling.valid Raw.machine p b.depth c) (syn : Calls.Synced b' c t)
    (steps : b'.steps = b.steps)
    (ran : effectAt Raw.machine Calls.engine p f t c.live.stack = .ok e) :
    Raw.step Raw.machine p b' e.advice c = Raw.step Raw.machine p b e.advice c := by
  apply Raw.Ceiling.sameStep steps cap
  intro x tail stmt next fid lock fold code top found call
  rw [top,effectAt,found] at ran
  have pos := callRoom (s := t) (stmt := stmt) ran call
  obtain ⟨len,height,_⟩ := syn
  unfold Calls.State.depth at height
  omega

theorem sameSpent (steps : b'.steps = b.steps) :
    spent Raw.machine b' c = spent Raw.machine b c := by simp only [spent,steps]

theorem hostMove (hosts : GateRaw.Drive.bodyless p = true)
    (hit : markedAt Raw.machine p c.live.stack = some k)
    (steps : b'.steps = b.steps) :
    Raw.step Raw.machine p b' {} c = Raw.step Raw.machine p b {} c ∧
    ∀ (D : Raw.Budget) (s : Calls.State) (out : Store), Calls.Synced D c s →
      Calls.Synced D (Raw.step Raw.machine p D {} c).state (Machine.put s out) := by
  match top : c.live.stack with
  | [] | .loop .. :: _ => rw [top] at hit; contradiction
  | .block x :: tail =>
    rw [top,markedAt] at hit
    cases found : Raw.machine.fetch x with
    | none => rw [found] at hit; contradiction
    | some pair =>
      obtain ⟨⟨kind,site,span⟩,rest⟩ := pair
      rw [found] at hit
      cases kind <;> try contradiction
      case Call dst callee args ghosts =>
        cases callee
        rename_i i
        cases idx : p.fns[i]? with
        | none => simp [marked,idx] at hit
        | some g =>
          cases tag : g.intrinsic with
          | none => simp [marked,idx,tag] at hit
          | some intr =>
            cases intr <;> simp [marked,idx,tag] at hit
            have empty := GateRaw.Drive.noBody hosts idx tag
            constructor
            · simp only [Raw.step,top,Raw.dispatch,found,Raw.fetch,steps,Raw.plan,Raw.invoke,idx,empty]
              split <;> rfl
            · intro D m out syn
              have frames := Calls.quietStep (p := p) (b := D) (adv := {}) top found rfl
                (by intro _ _ _ _ eq; cases eq; exact ⟨g,idx,empty⟩)
                (by simp) (by simp)
              unfold Calls.Synced
              rw [frames.1,frames.2]
              exact syn

#print axioms sameControl
#print axioms hostMove
end Makoto.S1.HostLive.Machine.VC.Depth
