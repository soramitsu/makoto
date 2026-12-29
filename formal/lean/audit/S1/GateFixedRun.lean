import GateFixedLoop

/-! Successful draw and main executions at a common step and fuel
    allowance, with the exact accepted byte, world and unconsumed tape. -/
namespace Makoto.S1.GateRaw.Entry.Fixed
open Schema Raw.Full HostLive
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

variable {p : Schema.Program} {f g h : Func} {sp gp mp : Spans} {obs : Obs}
  {tape : Machine.Tape obs} {rs : Replies} {last : Host.State} {x : Int}
  {draw main : Raw.Config Raw.Window}

/-- Unused driver fuel does not change a successful answer or its history. -/
theorem refuel {C S V E : Type} {cur : Raw.Cursor C} {m : Engine S V E} {b : Raw.Budget}
    {n more : Nat} {c : Raw.Config C} {s : S} {out : Raw.Full.Answer C S V}
    (ok : drive cur m p f b n c s = .success out) (room : n ≤ more) :
    drive cur m p f b more c s = .success out := by
  induction n generalizing c s out more with
  | zero => contradiction
  | succ n ih =>
    cases more with
    | zero => omega
    | succ more =>
      rw [drive] at ok ⊢
      split at ok <;> try contradiction
      rename_i available
      rw [if_neg available]
      cases eff : effectAt cur m p f s c.live.stack with
      | error => rw [eff] at ok; contradiction
      | ok d =>
        rw [eff] at ok
        dsimp only at ok ⊢
        split at ok <;> try contradiction
        rename_i good
        rw [if_pos good]
        cases st : (Raw.step cur p b d.advice c).status <;> cases val : d.result <;>
          rw [st,val] at ok <;> try exact ok
        cases ran : drive cur m p f b n (Raw.step cur p b d.advice c).state d.data with
        | rejected => rw [ran] at ok; contradiction
        | success a =>
          rw [ran] at ok
          rw [ih ran (Nat.le_of_succ_le_succ room)]
          exact ok

def result (p : Schema.Program) (f : Func) (i depth : Nat) (s : Store) (c : Raw.Config Raw.Window)
    (w : World) (tape : Machine.Tape obs) (steps fuel : Nat) : Machine.Result Raw.Window obs :=
  let b : Raw.Budget := ⟨steps,depth⟩
  drive Raw.machine (Machine.engine obs) p f b fuel c ⟨Calls.boot f i s b,w,tape⟩

def Completed (r : Machine.Result Raw.Window obs) (val : Raw.Full.Value)
    (w : World) (tail : Machine.Tape obs) : Prop :=
  ∃ out, r = .success out ∧ out.value = val ∧ out.memory.world = w ∧ out.memory.tape = tail

theorem together (d : Typed.Decl p f g sp gp) (m : Main p f h mp) (hosts : Drive.bodyless p = true)
    (dr : Raw.beginAt Raw.machine p 5 = some draw) (ma : Raw.beginAt Raw.machine p 6 = some main)
    (atSites : samples GateLoop.initial tape rs)
    (done : GateLoop.run GateLive.inputs GateLoop.initial rs = .returned x last []) (w : World) :
    1 ≤ x ∧ x ≤ 255 ∧ ∃ bound : Nat, ∀ steps fuel, bound ≤ steps → bound ≤ fuel →
      let world := GateLive.charge w rs.length
      let rest := drop tape rs.length
      Completed (result p f 5 2 initial draw w tape steps fuel) (number x .U8) world rest ∧
      Completed (result p h 6 3 blank main w tape steps fuel) (number 0 .U8) world rest := by
  have start := (begins d.toShape 0).1
  rw [← Raw.initial Raw.machine,dr,Option.map_some,Option.some.injEq] at start
  have open' := (opening m 0).1
  rw [← Raw.initial Raw.machine,ma,Option.map_some,Option.some.injEq] at open'
  change Raw.erase Raw.machine main = begin mp at open'
  obtain ⟨lo,hi,t,k,ds,bound,live,all⟩ := source d hosts atSites done w
  refine ⟨lo,hi,bound+k+ds.length+10,fun steps fuel room enough => ?_⟩
  dsimp only
  constructor
  · obtain ⟨_,_,ran,_⟩ := Drive.window start (all steps 0 (by omega)) rfl
    unfold result Completed
    dsimp only
    rw [(begins d.toShape steps).2.2]
    exact ⟨_,refuel ran (by omega),rfl,rfl,rfl⟩
  · obtain ⟨_,ran,ret,world,unused⟩ := Entry.run d m hosts live lo hi
      (all (steps-1) 0 (by omega)) (by change k+7 ≤ steps-1; omega) rfl rfl
    obtain ⟨out,did,_,val,charge,rest⟩ := Entry.window m open' ran
    rw [show 1+(steps-1) = steps by omega] at did
    refine ⟨out,refuel did ?_,val.trans ret,charge.trans world,rest.trans unused⟩
    change (ds.map (·.advice)).length+8+1 ≤ fuel
    rw [List.length_map]
    omega

#print axioms together
end Makoto.S1.GateRaw.Entry.Fixed
