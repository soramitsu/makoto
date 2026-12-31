import HostHeapDeclarations
import DataFuelStream

/-! An ordinary execution that returned or exhausted a budget has an
    identical history in the host and allocator drivers. A console
    read consumes a reply in Calls.State.input, without advancing
    the separate host tape. Every intermediate memory is retained. -/
namespace Makoto.S1.HostReserve.Bridge.Stream
open Schema Raw.Full HostLive HostBox
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3900000

variable {C : Type} {obs : Obs} {p : Schema.Program} {f : Func}
  {cur : Raw.Cursor C} {b : Raw.Budget} {n : Nat} {c : Raw.Config C}
  {s : Calls.State} {w : Effects.World} {rs : Machine.Tape obs}

def admit : Machine.VC.Ordinary C → Prop
  | .success _ => True
  | .rejected why .. => why = .limit

def attach (w : Effects.World) (rs : Machine.Tape obs) (s : Calls.State) :
    Machine.Memory obs := ⟨s,w,rs⟩

def image (w : Effects.World) (rs : Machine.Tape obs) :
    Machine.VC.Ordinary C → Machine.Result C obs
  | .rejected why i j => .rejected why i j
  | .success out => .success ⟨out.state,attach w rs out.memory,out.value,out.choices,
      out.history.map (attach w rs)⟩

theorem beforeAdmit (d : Calls.Change) (r : Machine.VC.Ordinary C) :
    admit (r.before d) ↔ admit r := by cases r <;> rfl

theorem beforeImage (d : Calls.Change) (r : Machine.VC.Ordinary C) :
    image w rs (r.before d) =
      (image w rs r).before ⟨attach w rs d.data,d.advice,d.result⟩ := by
  cases r <;> rfl

theorem host (decl : Machine.VC.NoHostBodies p = true)
    (ok : admit (drive cur Calls.engine p f b n c s)) :
    drive cur (Machine.engine obs) p f b n c (attach w rs s) =
      image w rs (drive cur Calls.engine p f b n c s) := by
  induction n generalizing c s with
  | zero => rfl
  | succ n ih =>
    rw [drive] at ok
    rw [drive,drive]
    cases time : spent cur b c with
    | true => rfl
    | false =>
      simp only [time,Bool.false_eq_true,if_false] at ok ⊢
      have ordinary : Machine.VC.usable (effectAt cur Calls.engine p f s c.live.stack) := by
        cases h : effectAt cur Calls.engine p f s c.live.stack with
        | ok => trivial
        | error why =>
          rw [h] at ok
          exact ok
      have same := Machine.unchanged (attach w rs s)
        (Machine.VC.unmarked (Machine.VC.notHost decl ordinary)) (f := f)
      change effectAt cur (Machine.engine obs) p f (attach w rs s) c.live.stack =
        Machine.ordinary _ (effectAt cur Calls.engine p f s c.live.stack) at same
      rw [same]
      cases h : effectAt cur Calls.engine p f s c.live.stack with
      | error => rfl
      | ok d =>
        rw [h] at ok
        have lift : Machine.ordinary (attach w rs s) (.ok d) =
            .ok ⟨attach w rs d.data,d.advice,d.result⟩ := rfl
        have shape : (Machine.engine obs).shape p f (attach w rs d.data) =
            Calls.engine.shape p f d.data := rfl
        have finish (v : Raw.Full.Value) :
            (Machine.engine obs).finish p f (attach w rs d.data) v =
            Calls.engine.finish p f d.data v := rfl
        simp only [lift,shape]
        cases typed : Calls.engine.shape p f d.data with
        | false => rfl
        | true =>
          simp only [typed,if_true] at ok ⊢
          cases status : (Raw.step cur p b d.advice c).status <;> cases ret : d.result <;> try rfl
          · rw [status,ret] at ok
            rw [beforeImage,ih ((beforeAdmit d _).mp ok),ret]
          · simp only [finish]
            split <;> rfl

theorem reserve (decl : Machine.VC.NoHostBodies p = true) (alloc : declarations p = true)
    (ok : admit (drive cur Calls.engine p f b n c s)) (o : Oracle)
    (next : Nat) (stock : List Nat) :
    drive cur (HostReserve.engine obs o) p f b n c (add next stock (attach w rs s)) =
      liftResult next stock (image w rs (drive cur Calls.engine p f b n c s)) := by
  have valid : Machine.VC.accept true (fun _ _ _ _ => True)
      (drive cur (Machine.engine obs) p f b n c (attach w rs s)) := by
    rw [host decl ok]
    cases ran : drive cur Calls.engine p f b n c s with
    | success => trivial
    | rejected =>
      rw [ran] at ok
      exact ⟨ok,rfl⟩
  rw [acceptedRun alloc valid,host decl ok]

#print axioms host
#print axioms reserve
end Makoto.S1.HostReserve.Bridge.Stream
