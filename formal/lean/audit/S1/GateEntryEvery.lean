import GateEntryLoop

/-! All outcomes at depths two and three, with arbitrary fuel and step limits.
    Success identifies the replies read at the live request sites. -/
namespace Makoto.S1.GateRaw.Entry
open Schema Raw.Full HostLive
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

def Exact {obs : Obs} (w : World) (tape : Machine.Tape obs) : Post obs :=
  fun mem val => val = number 0 .U8 ∧ ∃ rs x last, samples GateLoop.initial tape rs ∧
    GateLoop.admitted obs GateLive.inputs GateLoop.initial rs ∧
    GateLoop.run GateLive.inputs GateLoop.initial rs = .returned x last [] ∧
    GateLoop.Progress obs GateLive.inputs GateLoop.initial rs (.returned x last []) ∧
    1 ≤ x ∧ x ≤ 255 ∧ mem.world = GateLive.charge w rs.length ∧
      ∀ i, mem.tape i = tape (i + rs.length)

def Every (p : Schema.Program) (h : Func) (c : Raw.Config Raw.Window) : Prop :=
  ∀ (obs : Obs) (w : World) (tape : Machine.Tape obs) (steps fuel : Nat),
    let b : Raw.Budget := ⟨steps,3⟩
    let input : Machine.Memory obs := ⟨Calls.boot h 6 blank b,w,tape⟩
    match drive Raw.machine (Machine.engine obs) p h b fuel c input with
    | .rejected why .. => why = .limit
    | .success ans => Raw.Full.Correct Raw.machine (Machine.engine obs) p h b c input ans ∧
        Exact w tape ans.memory ans.value

variable {p : Schema.Program} {f g h : Func} {sp gp mp : Spans} {x : Int}
  {obs : Obs} {w : World} {tape : Machine.Tape obs}

theorem every {c : Raw.Config Raw.Window} (d : Typed.Decl p f g sp gp)
    (m : Main p f h mp) (hosts : Drive.bodyless p = true)
    (start : Raw.beginAt Raw.machine p 6 = some c) : Every p h c := by
  intro obs w tape steps fuel
  obtain ⟨source,boot,_⟩ := opening m steps
  rw [← Raw.initial Raw.machine,start,Option.map_some,Option.some.injEq] at source
  change Raw.erase Raw.machine c = begin mp at source
  have safe := allTapes d m hosts w tape fuel steps fuel (Nat.le_refl _)
  rw [← source,← simulates] at safe
  dsimp only
  rw [boot]
  cases ran : drive Raw.machine (Machine.engine obs) p h ⟨steps,3⟩ fuel c ⟨state blank,w,tape⟩ with
  | rejected => rw [ran] at safe; exact safe
  | success ans =>
    rw [ran] at safe
    have distinct : (Calls.engine.books (state blank)).Nodup := by
      simp [Raw.Full.Engine.books,Calls.engine,Calls.State.acts,state,Calls.Act.ids,blank,
        Calls.seen,empty,Raw.Full.Value.owners,Kind.owns]
    change report (.nested m) GateLoop.initial w tape ans.memory ans.value at safe
    obtain ⟨rs,x,last,ret,path,done,lo,hi,world,rest⟩ := safe
    have progress := GateLoop.draw path.valid
    rw [done] at progress
    exact ⟨Machine.correct distinct ran,ret,rs,x,last,path,path.valid,done,progress,lo,hi,world,rest⟩

def ExactDraw {obs : Obs} (w : World) (tape : Machine.Tape obs) : Post obs :=
  fun mem val => ∃ rs x last, val = number x .U8 ∧ samples GateLoop.initial tape rs ∧
    GateLoop.admitted obs GateLive.inputs GateLoop.initial rs ∧
    GateLoop.run GateLive.inputs GateLoop.initial rs = .returned x last [] ∧
    GateLoop.Progress obs GateLive.inputs GateLoop.initial rs (.returned x last []) ∧
    1 ≤ x ∧ x ≤ 255 ∧ mem.world = GateLive.charge w rs.length ∧
      ∀ i, mem.tape i = tape (i + rs.length)

def EveryDraw (p : Schema.Program) (f : Func) (c : Raw.Config Raw.Window) : Prop :=
  ∀ (obs : Obs) (w : World) (tape : Machine.Tape obs) (steps fuel : Nat),
    let b : Raw.Budget := ⟨steps,2⟩
    let input : Machine.Memory obs := ⟨Calls.boot f 5 initial b,w,tape⟩
    match drive Raw.machine (Machine.engine obs) p f b fuel c input with
    | .rejected why .. => why = .limit
    | .success ans => Raw.Full.Correct Raw.machine (Machine.engine obs) p f b c input ans ∧
        ExactDraw w tape ans.memory ans.value

theorem everyDraw {c : Raw.Config Raw.Window} (d : Typed.Decl p f g sp gp)
    (hosts : Drive.bodyless p = true)
    (start : Raw.beginAt Raw.machine p 5 = some c) : EveryDraw p f c := by
  intro obs w tape steps fuel
  obtain ⟨source,_,boot⟩ := begins d.toShape steps
  rw [← Raw.initial Raw.machine,start,Option.map_some,Option.some.injEq] at source
  have direct : Check 2 p f fuel (report (.direct : Mode p f) GateLoop.initial w tape)
      (entry sp) ⟨frame initial,w,tape⟩ := eitherRun d .direct hosts w tape fuel
  have safe := direct steps fuel (Nat.le_refl _)
  rw [← source,← simulates] at safe
  dsimp only
  rw [boot]
  cases ran : drive Raw.machine (Machine.engine obs) p f ⟨steps,2⟩ fuel c ⟨frame initial,w,tape⟩ with
  | rejected => rw [ran] at safe; exact safe
  | success ans =>
    rw [ran] at safe
    have distinct : (Calls.engine.books (frame initial)).Nodup := by
      simp [Raw.Full.Engine.books,Calls.engine,Calls.State.acts,frame,Calls.Act.ids,initialGood.nothing,
        show initial.retired = [] from rfl]
    change report (.direct : Mode p f) GateLoop.initial w tape ans.memory ans.value at safe
    obtain ⟨rs,x,last,ret,path,done,lo,hi,world,rest⟩ := safe
    have progress := GateLoop.draw path.valid
    rw [done] at progress
    exact ⟨Machine.correct distinct ran,rs,x,last,ret,path,path.valid,done,progress,lo,hi,world,rest⟩

#print axioms every
#print axioms everyDraw
end Makoto.S1.GateRaw.Entry
