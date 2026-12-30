import HostHeapLapControl

/-! For a single visit to the top, the guard decides whether to leave
    or to run the checked body and regain the invariant. Both paths
    retain a typed active frame and the suspended callers. -/
namespace Makoto.S1.HostReserve.StaticBox.Lap
open Schema Raw Full HostLive HostBox
open Across (point put path Cost)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def Plan.ticks (a : Plan) := 1 + a.head.ticks + a.body.ticks
def Plan.draws (a : Plan) := a.head.draws + a.body.draws
def Plan.depth (a : Plan) := max a.head.extra a.body.extra
def Plan.moves (a : Plan) := 2 * a.ticks + 3

def resume (l : Raw.Loop) (k : Spine Window) (again : Bool) : Spine Window :=
  if again then .loop l .top false::k else k

def status (a : Plan) (again : Bool) := if again then a.start else a.leave

variable {obs : Obs} {j : Job obs} {st u : Static.St} {k m v : Spine Window}
    {s t r : Memory obs} {tick at' done n d : Nat} {l : Raw.Loop} {a : Plan}

theorem price (ok : Checked j.p j.f l a) : a.draws + 1 ≤ a.ticks := by
  have head := ok.headDraws
  have body := ok.bodyDraws
  simp only [Plan.draws,Plan.ticks]
  omega

theorem turn (ok : Checked j.p j.f l a) (closed : Static.Sub j.p j.f a.back a.start)
    (ready : Ready j a.start s) (time : tick + a.ticks ≤ j.b.steps)
    (depth : j.saved.length + 1 + a.depth ≤ j.b.depth)
    (room : a.draws ≤ s.stock.length) (first : Bool) (k : Spine Window) :
    ∃ (t : Memory obs) (ticks moves : Nat) (again : Bool),
      0 < ticks ∧ ticks ≤ a.ticks ∧ 0 < moves ∧ moves ≤ a.moves ∧
      t.next ≤ s.next + a.draws ∧ s.stock.length ≤ t.stock.length + a.draws ∧
      Ready j (status a again) t ∧
      j.path moves tick (.loop l .top first::k) s (tick+ticks) (resume l k again) t := by
  simp only [Plan.moves,Plan.ticks,Plan.draws,Plan.depth] at time depth room ⊢
  have start := top (first := first) (l := l) (k := k) ready (tick := tick) (by omega)
  obtain ⟨mid,h,mh,th,fh,cursor,stock,here,head⟩ :=
    block (tick := tick+1) ok.head ready (by omega) (by omega) (by omega) (.loop l .head false::k)
  obtain ⟨guarded,q,equal,names,current,branch⟩ :=
    choose (l := l) here ok.test (tick+1+h) k
  have ran := join (join start head) branch
  cases q with
  | false =>
    refine ⟨guarded,1+h,1+mh+1,false,by omega,by omega,by omega,by omega,by omega,
      by rw [names];omega,current,?_⟩
    rw [← Nat.add_assoc]
    exact ran
  | true =>
    obtain ⟨last,b,mb,tb,fb,used,left,endBody,body⟩ :=
      block (tick := tick+1+h) ok.body current (by omega) (by omega) (by rw [names];omega)
        (.loop l .body false::k)
    have done := back (tick := tick+1+h+b) (l := l) (k := k) endBody
    refine ⟨last,1+h+b,1+mh+1+mb+1,true,by omega,by omega,by omega,by omega,by omega,
      by rw [names] at left;omega,endBody.weaken closed,?_⟩
    rw [← Nat.add_assoc,← Nat.add_assoc]
    exact join (join ran body) done

#print axioms price
#print axioms turn
end Makoto.S1.HostReserve.StaticBox.Lap
