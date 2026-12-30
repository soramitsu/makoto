import HostHeapReentrantPath

/-! Primitive actions use real execution steps. The scan's
    auxiliary branch costs are irrelevant to the fuel proof. -/
namespace Makoto.S1.HostReserve.StaticBox.Lap.Nested.Reentrant
open Layer (Kept)
open Schema Raw Full HostLive HostBox
open Across (point put path Cost)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable {obs : Obs} {j : Job obs} {st u v : Static.St} {k m h : Spine Window}
    {s t r : Memory obs} {tick at' n d i : Nat} {l : Raw.Loop}
    {a : Bound} {xs ys rest : Block} {x : Window}

def Sound (n : Nat) (j : Job obs) (visit : Scan) :=
  ∀ {st code u a}, visit st code = some (u,a) → Runs n j st code u

theorem embed {draws : Nat} (old : Across.Runs j.p j.f st xs u ⟨1,draws,0⟩)
    (price : draws ≤ 1) : Runs n j st xs u := by
  intro s tick x k rest d le ready pos depth room
  cases d
  · exact Reach.zero
  rename_i d
  obtain ⟨time,stock⟩ := room
  obtain ⟨y,ids,out,place,left,fixed,frame,ran⟩ :=
    old (s := s) (fid := j.fid) (x := x) (k := k) (saved := j.saved)
      (tick := tick) ready.declared ready.active ready.frame ready.aligned
      pos (by change tick+1 ≤ _;omega) (by change j.saved.length + 1 + 0 ≤ _;omega)
      (by change draws ≤ _;omega) j.oracle j.root
  have live := ready.write frame fixed draws ids
  change s.stock.length ≤ ids.length + draws at left
  refine Reach.one ran.live rfl (Reach.here ?_ ⟨y,rfl,place,live⟩)
  change tick + 1 + d ≤ j.b.steps ∧ d ≤ ids.length
  constructor <;> omega

theorem branch {cond : Schema.Operand} {w : Static.St} {site : Nat} {loc : Span}
    (quiet : Calls.gentle j.f (.If cond xs ys) = true)
    (tested : Static.operand j.p j.f st cond = some (.Bool,u))
    (left : Runs n j u xs v) (right : Runs n j u ys w)
    {out : Static.St} (common : Static.meet [v,w] = some out) :
    Runs n j st [⟨.If cond xs ys,site,loc⟩] out := by
  intro s tick x k rest d le ready pos depth room
  cases d
  · exact Reach.zero
  rename_i d
  simp only [Room] at room
  obtain ⟨y,found,place⟩ := Series.head pos
  obtain ⟨store,q,ran,fixed,frame⟩ := Fork.test (s := s) ready.frame
    (Calls.declaredParts ready.declared).2.1 quiet tested j.oracle
  let mid := put s 0 s.stock store
  have live : Ready j u mid := ready.write frame fixed 0 s.stock
  have start : j.path 1 tick (.block x::k) s (tick+1)
      (.block (machine.start (if q then xs else ys))::.block y::k) mid :=
    Fork.push found ran frame.shape rfl rfl (by omega)
  have sub {z} (mem : z ∈ [v,w]) : Static.Sub j.p j.f z out := by
    obtain ⟨_,join,less⟩ := Static.met (p := j.p) (f := j.f) mem
    cases Option.some.inj (common.symm.trans join)
    exact less
  refine Reach.one start rfl ?_
  cases q with
  | true =>
    have enough : Room j (tick+1) mid d :=
      ⟨by omega,by change _ ≤ s.stock.length;omega⟩
    refine Reach.bind (close left (by omega : d ≤ n) live (by omega) enough (.block y::k)) ?_
    rintro i z h r _ space ⟨rfl,ok⟩
    exact Reach.here space ⟨y,rfl,place,ok.weaken (sub (by simp))⟩
  | false =>
    have enough : Room j (tick+1) mid d :=
      ⟨by omega,by change _ ≤ s.stock.length;omega⟩
    refine Reach.bind (close right (by omega : d ≤ n) live (by omega) enough (.block y::k)) ?_
    rintro i z h r _ space ⟨rfl,ok⟩
    exact Reach.here space ⟨y,rfl,place,ok.weaken (sub (by simp))⟩

variable {visit : Scan} {op : Schema.Operand} {choices : List SwitchArm}
    {site : Nat} {loc : Span}

theorem selection (sub : Sound n j visit)
    (ok : switched j.p j.f visit st op choices = some (u,a)) :
    Runs n j st [⟨.Switch op choices,site,loc⟩] u := by
  intro s tick x k rest d le ready pos depth room
  cases d
  · exact Reach.zero
  rename_i d
  obtain ⟨_,permitted⟩ := Fork.chosen (fun h => count h) (projected ok n)
  obtain ⟨y,found,place⟩ := Series.head pos
  obtain ⟨out,adv,arm,start,post,cost,ran,plan,solo,fixed,frame,body,less,_,_,_⟩ :=
    permitted (s := s) (Calls.declaredParts ready.declared).2.1 ready.frame j.oracle site loc
  obtain ⟨⟨z,price⟩,scan,eq⟩ := Option.map_eq_some_iff.mp body
  cases eq
  let mid := put s 0 s.stock out
  have live : Ready j start mid := ready.write frame fixed 0 s.stock
  have enter : j.path 1 tick (.block x::k) s (tick+1)
      (.block (machine.start arm)::.block y::k) mid :=
    Fork.push found ran frame.shape plan solo (by have := room.1;omega)
  have enough : Room j (tick+1) mid d := by
    obtain ⟨ticks,stock⟩ := room
    exact ⟨by omega,by change _ ≤ s.stock.length;omega⟩
  refine Reach.one enter rfl (Reach.bind (close (sub scan) (by omega : d ≤ n) live (by omega) enough (.block y::k)) ?_)
  rintro i z _ t _ paid ⟨rfl,held⟩
  exact Reach.here paid ⟨y,rfl,place,held.weaken less⟩

#print axioms embed
#print axioms branch
#print axioms selection
end Makoto.S1.HostReserve.StaticBox.Lap.Nested.Reentrant
