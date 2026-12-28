import GateDrivePath

/-! Every admitted finite prefix returning a byte has a real successful
    execution of the host-extended driver. Both cursors replay the same
    data, advice, timing and effect history. This is an existence result
    for replies that have been supplied, not termination for every tape. -/
namespace Makoto.S1.GateRaw.Drive
open Schema Raw.Full HostLive
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {p : Schema.Program} {f g : Func} {sp gp : Spans} {s : Store} {obs : Obs}
  {w : World} {rs rest : Replies} {a : Host.State} {x : Int}

abbrev Output (C : Type) (obs : Obs) := Raw.Full.Answer C (Machine.Memory obs) Raw.Full.Value

theorem pushed (ds : Events obs) (c : Cursor) (m : Machine.Memory obs) (v : Raw.Full.Value) :
    push ds (.success ⟨c,m,v,[],[]⟩) =
      .success ⟨c,m,v,ds.map (·.advice),ds.map (·.data)⟩ := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    change Outcome.before d (push ds _) = _
    rw [ih]
    rfl

private theorem distinct : (Calls.engine.books (frame initial)).Nodup := by
  have empty := initialGood.nothing
  simp [Raw.Full.Engine.books,Calls.engine,Calls.State.acts,frame,Calls.Act.ids,empty,
    show initial.retired = [] from rfl]

/-- Project the successful source outcome back to the driver with a
    window cursor. Correct supplies its ownership, shape and advice laws. -/
theorem window {c : Raw.Config Raw.Window} {steps ticks fuel : Nat} {out : Output Raw.Block obs}
    {tape : Machine.Tape obs}
    (erase : Raw.erase Raw.machine c = entry sp)
    (did : drive Raw.source (Machine.engine obs) p f ⟨steps,2⟩ fuel
      (entry sp) ⟨frame initial,w,tape⟩ = .success out)
    (time : out.state = control doneStack ticks) :
    ∃ last : Raw.Config Raw.Window, Raw.erase Raw.machine last = control doneStack ticks ∧
      drive Raw.machine (Machine.engine obs) p f ⟨steps,2⟩ fuel c ⟨frame initial,w,tape⟩ =
        .success ⟨last,out.memory,out.value,out.choices,out.history⟩ ∧
      Raw.Full.Correct Raw.machine (Machine.engine obs) p f ⟨steps,2⟩ c ⟨frame initial,w,tape⟩
        ⟨last,out.memory,out.value,out.choices,out.history⟩ := by
  rw [← erase,← simulates] at did
  cases run : drive Raw.machine (Machine.engine obs) p f ⟨steps,2⟩ fuel c ⟨frame initial,w,tape⟩ with
  | rejected => rw [run] at did; contradiction
  | success actual =>
    rw [run] at did
    cases did
    exact ⟨actual.state,time,rfl,Machine.correct distinct run⟩

/-- Choose the remaining tape freely. The consumed replies are fixed by
    the given execution of GateLoop. All larger step and recursion budgets
    produce the same success record on the source cursor. -/
theorem returning (h : Typed.Decl p f g sp gp) (hosts : bodyless p = true)
    (allowed : GateLoop.admitted obs GateLive.inputs GateLoop.initial rs)
    (stopped : GateLoop.run GateLive.inputs GateLoop.initial rs = .returned x a rest)
    (w : World) (tail : Machine.Tape obs) :
    1 ≤ x ∧ x ≤ 255 ∧
    ∃ (c : Raw.Config Raw.Window) (t : Store) (ticks : Nat)
      (tape : Machine.Tape obs) (ds : Events obs) (bound : Nat),
      Raw.beginAt Raw.machine p 5 = some c ∧ Raw.erase Raw.machine c = entry sp ∧
      Calls.prepare p f [] = some initial ∧ LoopStore t a ∧ t.inventory = [] ∧
      Feeds p f tape rs tail rest ∧
      ∀ steps fuel, bound ≤ steps →
        let budget : Raw.Budget := ⟨steps,2⟩
        let begin' : Machine.Memory obs := ⟨Calls.boot f 5 initial budget,w,tape⟩
        let final : Machine.Memory obs :=
          ⟨frame t,GateLive.charge w (rs.length-rest.length),tail⟩
        let reply := number x .U8
        let result : Output Raw.Block obs :=
          ⟨control doneStack ticks,final,reply,ds.map (·.advice),ds.map (·.data)⟩
        drive Raw.source (Machine.engine obs) p f budget (ds.length+fuel) (entry sp) begin' =
          .success result ∧
        ∃ last : Raw.Config Raw.Window, Raw.erase Raw.machine last = control doneStack ticks ∧
          drive Raw.machine (Machine.engine obs) p f budget (ds.length+fuel) c begin' =
            .success ⟨last,final,reply,result.choices,result.history⟩ ∧
          Raw.Full.Correct Raw.machine (Machine.engine obs) p f budget c begin'
            ⟨last,final,reply,result.choices,result.history⟩ := by
  have execution := Typed.draw h allowed w
  dsimp only at execution
  rw [stopped] at execution
  obtain ⟨progress,_,t,ticks,live,inventory,finish,walk,c,_,_,init,erase,_⟩ := execution
  obtain ⟨_,_,_,_,_,_,_,_,_,_,lo,hi⟩ := progress
  obtain ⟨tape,ds,bound,feeds,run⟩ := realize h.main hosts walk tail
  refine ⟨lo,hi,c,t,ticks,tape,ds,bound,init,erase,h.start,live,inventory,feeds,?_⟩
  intro steps fuel room
  have ok := run steps fuel room finish
  simp only [answer,continuation,pushed] at ok
  dsimp only
  rw [(begins h.toShape steps).2.2]
  exact ⟨ok,window erase ok rfl⟩

/-- A waiting prefix leaves the driver at the next call with its tape
    and any remaining fuel intact. There is no implicit EOF success. -/
theorem waiting (h : Typed.Decl p f g sp gp) (hosts : bodyless p = true)
    (allowed : GateLoop.admitted obs GateLive.inputs GateLoop.initial rs)
    (stopped : GateLoop.run GateLive.inputs GateLoop.initial rs = .waiting a)
    (w : World) (tail : Machine.Tape obs) :
    ∃ (t : Store) (ticks : Nat) (tape : Machine.Tape obs) (ds : Events obs) (bound : Nat),
      LoopStore t a ∧ Feeds p f tape rs tail [] ∧
      ∀ steps fuel, bound ≤ steps →
        drive Raw.source (Machine.engine obs) p f ⟨steps,2⟩ (ds.length+fuel)
          (entry sp) ⟨frame initial,w,tape⟩ =
        push ds (drive Raw.source (Machine.engine obs) p f ⟨steps,2⟩ fuel
          (control (atCall sp) ticks) ⟨frame t,GateLive.charge w rs.length,tail⟩) := by
  have execution := Typed.draw h allowed w
  dsimp only at execution
  rw [stopped] at execution
  obtain ⟨_,_,t,ticks,live,_,finish,walk,_⟩ := execution
  obtain ⟨tape,ds,bound,feeds,ran⟩ := realize h.main hosts walk tail
  refine ⟨t,ticks,tape,ds,bound,live,feeds,fun steps fuel room => ?_⟩
  have eq := ran steps fuel room finish
  simp only [GateLive.unused,List.length_nil,Nat.sub_zero] at eq
  exact eq

#print axioms returning
#print axioms waiting
end Makoto.S1.GateRaw.Drive
