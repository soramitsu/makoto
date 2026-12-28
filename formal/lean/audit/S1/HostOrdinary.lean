import GateDrivePlain
import HostConditionPackage

/-! A successful ordinary step cannot be a host call. The same holds
    of a depth refusal, since only a call with a body can request
    another activation. This works for arbitrary program cursors. -/
namespace Makoto.S1.HostLive.Machine.VC
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000

variable {C : Type} {obs : Obs} {p : Schema.Program} {f : Func} {k : StmtKind}
  {m : Calls.State} {w : Effects.World} {b : Raw.Budget} {n : Nat}
  {cur : Raw.Cursor C} {c : Raw.Config C} {Q : Machine.Goal C} {limit : Bool}

abbrev NoHostBodies := GateRaw.Drive.bodyless

theorem limitPlain (decl : NoHostBodies p = true)
    (bad : Calls.perform p m k = .error .limit) : marked p k = false := by
  cases k <;> try rfl
  case Call dst callee args ghosts =>
    cases callee
    rename_i i
    simp only [Calls.perform,bindError,mustError,reqError,mustOk,reqOk,reduceCtorEq,
      and_false,false_or] at bad
    obtain ⟨_,_,_,_,bad⟩ := bad
    simp only [Calls.reach,bindError,mustError,mustOk,reduceCtorEq,and_false,false_or] at bad
    obtain ⟨g,_,bad⟩ := bad
    split at bad
    · exact absurd bad Calls.serveLimit
    split at bad
    · unfold Calls.emit at bad; split at bad <;> cases bad
    split at bad
    · simp only [Calls.receive,bindError,mustError,pureError,reduceCtorEq,and_false,
        exists_false,or_false] at bad
    obtain ⟨_,h,index,sig⟩ := Calls.callLimit bad
    obtain ⟨code,body⟩ := Calls.hasBody sig
    simp only [marked,index,Option.bind_some]
    cases tag : h.intrinsic with
    | none => rfl
    | some intr =>
      cases intr <;> try rfl
      have empty := GateRaw.Drive.noBody decl index tag
      rw [empty] at body
      contradiction

def usable : X Calls.Change → Prop
  | .ok _ => True
  | .error why => why = .limit

theorem notHost {stack : Raw.Spine C} (decl : NoHostBodies p = true)
    (ok : usable (effectAt cur Calls.engine p f m stack)) :
    markedAt cur p stack = none := by
  match stack with
  | [] | .loop .. :: _ => rfl
  | .block x :: _ =>
    rw [effectAt] at ok
    rw [markedAt]
    cases found : cur.fetch x with
    | none => rfl
    | some pair =>
      obtain ⟨stmt,next⟩ := pair
      rw [found] at ok
      change usable (Calls.perform p m stmt.kind) at ok
      have plain : marked p stmt.kind = false := by
        cases act : Calls.perform p m stmt.kind with
        | ok d => exact GateRaw.Drive.unmarked decl act
        | error why =>
          rw [act] at ok
          change why = .limit at ok
          subst why
          exact limitPlain decl act
      simp [plain]

abbrev Ordinary (C : Type) := Outcome C Calls.State Raw.Full.Value Raw.Full.Fault

def admits (limit : Bool) (Q : Machine.Goal C) (w : Effects.World) : Ordinary C → Prop
  | .success out => Q out.state out.memory w out.value
  | .rejected why .. => why = .limit ∧ limit = true

theorem ordinaryBefore (d : Calls.Change) (out : Ordinary C) :
    admits limit Q w (out.before d) ↔ admits limit Q w out := by cases out <;> rfl

def accepts (cur : Raw.Cursor C) (p : Schema.Program) (f : Func) (b : Raw.Budget)
    (limit : Bool) (Q : Machine.Goal C) (n : Nat) : Continue C :=
  fun c m w => admits limit Q w (drive cur Calls.engine p f b n c m)

theorem ordinaryStep (room : spent cur b c = false) :
    accepts cur p f b limit Q (n+1) c m w ↔
    follow cur p b limit Q (accepts cur p f b limit Q n) c w
      (effectAt cur Calls.engine p f m c.live.stack) := by
  rw [accepts,drive]
  simp only [room,Bool.false_eq_true,ite_false]
  cases effectAt cur Calls.engine p f m c.live.stack with
  | error => rfl
  | ok d =>
    cases typed : Calls.engine.shape p f d.data with
    | false =>
      change Calls.shape p d.data = false at typed
      simp [Calls.engine,typed,admits,follow]
    | true =>
      change Calls.shape p d.data = true at typed
      simp only [follow,typed,true_and]
      cases status : (Raw.step cur p b d.advice c).status <;> cases ret : d.result <;>
        simp [Calls.engine,admits,accepts,typed]
      all_goals try exact ordinaryBefore _ _
      rename_i v
      cases finish : Calls.finish p d.data v <;> simp

theorem lift (decl : NoHostBodies p = true)
    (ok : accepts cur p f b limit Q n c m w) :
    generate cur p f obs b limit Q n c m w := by
  induction n generalizing c m w with
  | zero => exact ok.2
  | succ n ih =>
    rw [generate,step]
    cases room : spent cur b c with
    | true =>
      simp only [accepts,drive,room,ite_true,admits] at ok
      exact ok.2
    | false =>
      have next := (ordinaryStep room).mp ok
      have possible : usable (effectAt cur Calls.engine p f m c.live.stack) := by
        cases d : effectAt cur Calls.engine p f m c.live.stack with
        | ok => trivial
        | error => rw [d] at next; exact next.1
      rw [notHost decl possible]
      exact stronger (fun _ _ _ h => ih h) next

variable {i : Nat} {args : List Raw.Full.Value} {input : Calls.Oracle} {post : Contract}

theorem liftEntry (decl : NoHostBodies p = true) (depth : 0 < b.depth)
    (idx : p.fns[i]? = some f)
    (ok : admits limit (post p f) w (Calls.enter p i args b n input)) :
    conditions p i args input obs w b n limit post := by
  refine ⟨depth,?_⟩
  simp only [Calls.enter,Nat.ne_of_gt depth,ite_false,idx] at ok
  cases first : Raw.beginAt Raw.machine p i with
  | none =>
    rw [first] at ok
    exact False.elim (by simp [admits] at ok)
  | some z =>
    rw [first] at ok
    dsimp only at ok
    cases prepared : Calls.prepare p f args with
    | none =>
      rw [prepared] at ok
      exact False.elim (by simp [admits] at ok)
    | some store =>
      rw [prepared] at ok
      have start : initial p i args = some (f,z,store) := by simp [initial,idx,first,prepared]
      rw [start]
      exact lift decl ok

#print axioms liftEntry
#print axioms notHost
#print axioms ordinaryStep
end Makoto.S1.HostLive.Machine.VC
