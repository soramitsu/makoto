import GateEntryInner

/-! An actual oracle, including one that depends on the previous buffer,
    determines its next reply at the current checked site. -/
namespace Makoto.S1.GateRaw.Entry
open Schema Raw.Full HostLive
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

def current {obs : Obs} (a : Host.State) (tape : Machine.Tape obs) :=
  (tape 0 (GateLive.site a.buf)).val

def change (a : Host.State) (r : Host.Reply) := GateLoop.advance GateLive.inputs a r

def samples {obs : Obs} (a : Host.State) (tape : Machine.Tape obs) : Replies → Prop
  | [] => True
  | r::rs => r = current a tape ∧ samples (change a r) (Machine.tail tape) rs

def Mode.output {p : Schema.Program} {f : Func} (mode : Mode p f) (x : Int) : Raw.Full.Value :=
  match mode with
  | .direct => number x .U8
  | .nested _ => number 0 .U8

def report {obs : Obs} {p : Schema.Program} {f : Func} (mode : Mode p f) (a : Host.State) (w : World) (tape : Machine.Tape obs) : Post obs :=
  fun mem val => ∃ rs x last, val = mode.output x ∧ samples a tape rs ∧
    GateLoop.run GateLive.inputs a rs = .returned x last [] ∧ 1 ≤ x ∧ x ≤ 255 ∧
    mem.world = GateLive.charge w rs.length ∧ ∀ i, mem.tape i = tape (i + rs.length)

variable {p : Schema.Program} {f g h : Func} {sp gp mp : Spans} {x : Int}
  {obs : Obs} {w : World} {tape : Machine.Tape obs}

variable {mode : Mode p f} {a : Host.State} {s : Store} {n ticks : Nat} {Q : Post obs}

theorem allowed (a : Host.State) (tape : Machine.Tape obs) :
    Host.Admitted obs (GateRandom.request 1 GateLive.inputs) a (current a tape) :=
  GateLive.admitted.mp (tape 0 (GateLive.site a.buf)).property

theorem samples.valid {rs : Replies} (ok : samples a tape rs) :
    GateLoop.admitted obs GateLive.inputs a rs := by
  induction rs generalizing a tape with
  | nil => trivial
  | cons r rs ih =>
    obtain ⟨rfl,more⟩ := ok
    exact ⟨allowed a tape,fun _ => ih more⟩

theorem retryReport {mem : Machine.Memory obs} {val : Raw.Full.Value}
    (again : GateLoop.accepts (change a (current a tape)) = false)
    (later : report mode (change a (current a tape)) (Host.charge .random w)
      (Machine.tail tape) mem val) : report mode a w tape mem val := by
  obtain ⟨rs,x,last,ret,sampled,done,lo,hi,world,unused⟩ := later
  refine ⟨current a tape::rs,x,last,ret,⟨rfl,sampled⟩,?_,lo,hi,?_,?_⟩
  · unfold change at again
    rw [GateLoop.run,if_neg (show ¬ _ from Bool.eq_false_iff.mp again)]
    exact done
  · rw [world]
    simp [GateLive.charge,Host.charge,Host.shape,Effects.World.step,Effects.Event.kind,List.replicate_succ]
  · intro i
    rw [unused]
    simp [Machine.tail,Nat.add_assoc]

theorem accepted (one : GateLoop.One a)
    (hit : GateLoop.accepts (change a (current a tape)) = true) :
    let x := GateLoop.byte (change a (current a tape)).buf
    1 ≤ x ∧ x ≤ 255 ∧
      GateLoop.run GateLive.inputs a [current a tape] =
        .returned x (change a (current a tape)) [] := by
  have ok : GateLoop.admitted obs GateLive.inputs a [current a tape] :=
    ⟨allowed a tape,fun _ => trivial⟩
  have ran : GateLoop.run GateLive.inputs a [current a tape] =
      .returned (GateLoop.byte (change a (current a tape)).buf) (change a (current a tape)) [] := by
    unfold change at hit
    rw [GateLoop.run,if_pos hit]
    rfl
  have progress := GateLoop.progress one ok
  rw [ran] at progress
  obtain ⟨_,_,_,_,_,_,_,_,_,_,lo,hi⟩ := progress
  exact ⟨lo,hi,ran⟩

theorem requestStep (d : Typed.Decl p f g sp gp) (mode : Mode p f) (live : LoopStore s a)
    (ty : Typed.Typed p f s) (w : World) (tape : Machine.Tape obs) :
    let b := change a (current a tape)
    let t := HostLive.write s 1 (some 0) b
    LoopStore t b ∧ Typed.Typed p f t ∧ t.locals[1]? = some (number b.status .I64) ∧
      (inside mode n Q (control (.block (rest sp) :: inLoop sp) (ticks+1))
          ⟨frame t,Host.charge .random w,Machine.tail tape⟩ →
       inside mode (n+1) Q (control (atCall sp) ticks) ⟨frame s,w,tape⟩) := by
  have place := live.ready d.toShape
  have check : Machine.check p (frame s) GateLive.kind = some (f,GateLive.site a.buf) := by
    simp [Machine.check,frame,d.main,place,Machine.writable,guard]
  have done := (GateLive.round place live.one (allowed a tape) w).1
  have eff := Machine.host (rs := tape) (w := w) check done
  obtain ⟨preserved,typed,status,_⟩ :=
    Typed.host (rs := []) (n := ticks) (w := w) d live ty (allowed a tape)
  refine ⟨preserved,typed,status,fun post =>
    inner (c := control (atCall sp) ticks) (z := control (.block (rest sp) :: inLoop sp) (ticks+1))
      (v := none) (adv := {}) mode eff (Typed.frameShape d typed) ?_ post⟩
  obtain ⟨g,found,noBody⟩ := d.host
  refine Typed.advance (op := .next) ?_ rfl (fun _ => rfl)
  simp [GateLive.kind,Raw.plan,Raw.invoke,found,noBody]

end Makoto.S1.GateRaw.Entry
