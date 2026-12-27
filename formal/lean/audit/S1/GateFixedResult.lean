import GateFixedRun

/-! Termination criterion at the two certified stack depths. The quantifier
    over oracles is outside the budget. The relevant finite prefix samples
    the actual request sites, so a retry may affect the next reply. -/
namespace Makoto.S1.GateRaw.Entry.Fixed
open Schema Raw.Full HostLive
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

variable {p : Schema.Program} {f g h : Func} {sp gp mp : Spans} {obs : Obs}
  {tape : Machine.Tape obs} {draw main : Raw.Config Raw.Window}

def Hit (tape : Machine.Tape obs) : Prop :=
  ∃ rs x last, samples GateLoop.initial tape rs ∧
    GateLoop.run GateLive.inputs GateLoop.initial rs = .returned x last []

abbrev Runs (obs : Obs) := Nat → Nat → Machine.Result Raw.Window obs

def Returns (r : Runs obs) : Prop :=
  ∃ steps fuel out, r steps fuel = .success out

def Limits (r : Runs obs) : Prop :=
  ∀ steps fuel, ∃ site ticks, r steps fuel = .rejected .limit site ticks

def Eventual (direct nested : Runs obs) (w : World) (tape : Machine.Tape obs) : Prop :=
  ∀ rs x last, samples GateLoop.initial tape rs →
    GateLoop.run GateLive.inputs GateLoop.initial rs = .returned x last [] →
    1 ≤ x ∧ x ≤ 255 ∧ ∃ bound : Nat, ∀ steps fuel, bound ≤ steps → bound ≤ fuel →
      let world := GateLive.charge w rs.length
      let rest := drop tape rs.length
      Completed (direct steps fuel) (number x .U8) world rest ∧
      Completed (nested steps fuel) (number 0 .U8) world rest

structure Criterion (direct nested : Runs obs) (w : World) (tape : Machine.Tape obs) : Prop where
  eventual : Eventual direct nested w tape
  drawIff : Returns direct ↔ Hit tape
  mainIff : Returns nested ↔ Hit tape
  noHit : ¬ Hit tape → Limits direct ∧ Limits nested

private theorem classify {r : Runs obs}
    (safe : ∀ steps fuel, match r steps fuel with
      | .rejected why .. => why = .limit
      | .success _ => Hit tape)
    (complete : Hit tape → Returns r) :
    (Returns r ↔ Hit tape) ∧ (¬ Hit tape → Limits r) := by
  constructor
  · refine ⟨?_,complete⟩
    rintro ⟨steps,fuel,out,ok⟩
    specialize safe steps fuel
    rw [ok] at safe
    exact safe
  · intro no steps fuel
    specialize safe steps fuel
    cases ran : r steps fuel with
    | rejected why i n =>
      rw [ran] at safe
      change why = .limit at safe
      exact ⟨i,n,by rw [safe]⟩
    | success =>
      rw [ran] at safe
      exact False.elim (no safe)

theorem criterion (d : Typed.Decl p f g sp gp) (m : Main p f h mp) (hosts : Drive.bodyless p = true)
    (dr : Raw.beginAt Raw.machine p 5 = some draw) (ma : Raw.beginAt Raw.machine p 6 = some main)
    (w : World) (tape : Machine.Tape obs) :
    Criterion (result p f 5 2 initial draw w tape) (result p h 6 3 blank main w tape) w tape := by
  have event : Eventual (result p f 5 2 initial draw w tape) (result p h 6 3 blank main w tape)
      w tape := fun _ _ _ atSites done => together d m hosts dr ma atSites done w
  have both : Hit tape → Returns (result p f 5 2 initial draw w tape) ∧
      Returns (result p h 6 3 blank main w tape) := by
    rintro ⟨rs,x,last,path,done⟩
    obtain ⟨_,_,n,enough⟩ := event rs x last path done
    obtain ⟨⟨a,ran,_⟩,⟨b,did,_⟩⟩ := enough n n (Nat.le_refl _) (Nat.le_refl _)
    exact ⟨⟨n,n,a,ran⟩,n,n,b,did⟩
  have dir := classify (r := result p f 5 2 initial draw w tape) (tape := tape)
    (fun steps fuel => by
      have safe := everyDraw d hosts dr obs w tape steps fuel
      dsimp only at safe
      cases ran : result p f 5 2 initial draw w tape steps fuel with
      | rejected => unfold result at ran; dsimp only at ran; rw [ran] at safe; exact safe
      | success =>
        unfold result at ran
        dsimp only at ran
        rw [ran] at safe
        obtain ⟨_,rs,x,last,_,path,_,done,_⟩ := safe
        exact ⟨rs,x,last,path,done⟩)
    (fun hit => (both hit).1)
  have top := classify (r := result p h 6 3 blank main w tape) (tape := tape)
    (fun steps fuel => by
      have safe := every d m hosts ma obs w tape steps fuel
      dsimp only at safe
      cases ran : result p h 6 3 blank main w tape steps fuel with
      | rejected => unfold result at ran; dsimp only at ran; rw [ran] at safe; exact safe
      | success =>
        unfold result at ran
        dsimp only at ran
        rw [ran] at safe
        obtain ⟨_,_,rs,x,last,path,_,done,_⟩ := safe
        exact ⟨rs,x,last,path,done⟩)
    (fun hit => (both hit).2)
  exact ⟨event,dir.1,top.1,fun missing => ⟨dir.2 missing,top.2 missing⟩⟩

theorem sound {bs : List UInt8} (ok : Entry.verify bs = true) :
    ∃ p f h draw main, (∀ q, Raw.Represents bs q ↔ q = p) ∧ p.entry = some 6 ∧
      p.fns[5]? = some f ∧ p.fns[6]? = some h ∧
      Raw.beginAt Raw.machine p 5 = some draw ∧ Raw.beginAt Raw.machine p 6 = some main ∧
      Calls.prepare p f [] = some initial ∧ Calls.prepare p h [] = some blank ∧
      ∀ (obs : Obs) (w : World) (tape : Machine.Tape obs),
        Criterion (result p f 5 2 initial draw w tape) (result p h 6 3 blank main w tape) w tape := by
  obtain ⟨p,f,g,h,sp,gp,mp,unique,d,hosts,m⟩ := identify ok
  have dr := (begins d.toShape 0).1
  have ma := (opening m 0).1
  rw [← Raw.initial Raw.machine] at dr ma
  obtain ⟨draw,start,_⟩ := Option.map_eq_some_iff.mp dr
  obtain ⟨main,open',_⟩ := Option.map_eq_some_iff.mp ma
  exact ⟨p,f,h,draw,main,unique,m.entry,d.main,m.main,start,open',d.start,m.start,
    fun _ => criterion d m hosts start open'⟩

#print axioms sound
end Makoto.S1.GateRaw.Entry.Fixed
