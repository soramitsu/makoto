import HostHeapLayerPath

/-! Rejoin after a checked arm only when execution actually pops it.
    Branching and payload binding leave the saved stack intact. -/
namespace Makoto.S1.HostReserve.StaticBox.Lap.Nested.Layer
open Schema Raw Full HostLive HostBox
open Across (point put path Cost)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable {obs : Obs} {j : Job obs} {st u v : Static.St} {k m h : Spine Window}
    {s t r : Memory obs} {tick at' n d extra : Nat} {l : Raw.Loop}
    {a b : Bound} {xs ys rest : Block} {x : Window}

def Sound (j : Job obs) (visit : Scan) :=
  ∀ {st code u a}, visit st code = some (u,a) → Runs j st code u a

theorem embed {cost : Cost} (old : Fork.Runs j.p j.f st xs u cost)
    (price : cost.draws ≤ cost.ticks) : Runs j st xs u (atom cost) := by
  intro s tick x k rest extra n ready pos depth room
  change Room _ _ _ (cost.ticks + extra) at room
  obtain ⟨time,stock⟩ := room
  obtain ⟨y,ids,out,c,d,m,place,tc,dc,_,left,fixed,frame,ran⟩ :=
    old (s := s) (fid := j.fid) (x := x) (k := k) (saved := j.saved)
      (tick := tick) ready.declared ready.active ready.frame ready.aligned
      pos (by omega) depth (by omega) j.oracle j.root
  have live := ready.write frame fixed d ids
  right
  refine ⟨m,tick+c,.block y::k,put s d ids out,ran,rfl,
    y,rfl,place,live,by omega,?_⟩
  change extra ≤ ids.length
  omega

theorem close (run : Runs j st xs u a) (ready : Ready j st s)
    (depth : j.saved.length + 1 + a.depth ≤ j.b.depth)
    (room : Room j tick s (a.work n + extra)) (k : Spine Window) :
    Reach j n tick (.block (machine.start xs)::k) s (After j u k extra) := by
  have start : machine.rest (machine.start xs) = xs ++ [] := by
    rw [List.append_nil];exact machine.init _
  refine Reach.bind (run ready start depth room) ?_
  rintro z h r ⟨y,rfl,done,live,enough⟩
  exact Reach.before (Lap.pop (k := k) done live) rfl (Reach.here ⟨rfl,live,enough⟩)

theorem branch {cond : Schema.Operand} {w : Static.St} {site : Nat} {loc : Span}
    (quiet : Calls.gentle j.f (.If cond xs ys) = true)
    (tested : Static.operand j.p j.f st cond = some (.Bool,u))
    (left : Runs j u xs v a) (right : Runs j u ys w b)
    {out : Static.St} (common : Static.meet [v,w] = some out) :
    Runs j st [⟨.If cond xs ys,site,loc⟩] out (branches a b) := by
  intro s tick x k rest extra n ready pos depth room
  simp only [branches,Room] at depth room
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
  refine Reach.before start rfl ?_
  cases q with
  | true =>
    have enough : Room j (tick+1) mid (a.work n + extra) :=
      ⟨by omega,by change _ ≤ s.stock.length;omega⟩
    refine Reach.bind (close left live (by omega) enough (.block y::k)) ?_
    rintro z h r ⟨rfl,ok,space⟩
    exact Reach.here ⟨y,rfl,place,ok.weaken (sub (by simp)),space⟩
  | false =>
    have enough : Room j (tick+1) mid (b.work n + extra) :=
      ⟨by omega,by change _ ≤ s.stock.length;omega⟩
    refine Reach.bind (close right live (by omega) enough (.block y::k)) ?_
    rintro z h r ⟨rfl,ok,space⟩
    exact Reach.here ⟨y,rfl,place,ok.weaken (sub (by simp)),space⟩

variable {visit : Scan} {op : Schema.Operand} {choices : List SwitchArm}
    {site : Nat} {loc : Span}

theorem selection (sub : Sound j visit)
    (ok : switched j.p j.f visit st op choices = some (u,a)) :
    Runs j st [⟨.Switch op choices,site,loc⟩] u a := by
  intro s tick x k rest extra n ready pos depth room
  obtain ⟨_,permitted⟩ := Fork.chosen (fun h => count h) (projected ok n)
  obtain ⟨y,found,place⟩ := Series.head pos
  obtain ⟨out,adv,arm,start,post,cost,ran,plan,solo,fixed,frame,body,less,time,cap,_⟩ :=
    permitted (s := s) (Calls.declaredParts ready.declared).2.1 ready.frame j.oracle site loc
  obtain ⟨⟨z,price⟩,scan,eq⟩ := Option.map_eq_some_iff.mp body
  cases eq
  change price.work n + 1 ≤ a.work n at time
  change price.depth ≤ a.depth at cap
  let mid := put s 0 s.stock out
  have live : Ready j start mid := ready.write frame fixed 0 s.stock
  have enter : j.path 1 tick (.block x::k) s (tick+1)
      (.block (machine.start arm)::.block y::k) mid :=
    Fork.push found ran frame.shape plan solo (by have := room.1;omega)
  have enough : Room j (tick+1) mid (price.work n + extra) := by
    obtain ⟨ticks,stock⟩ := room
    exact ⟨by omega,by change _ ≤ s.stock.length;omega⟩
  refine Reach.before enter rfl (Reach.bind (close (sub scan) live (by omega) enough (.block y::k)) ?_)
  rintro z _ t ⟨rfl,held,paid⟩
  exact Reach.here ⟨y,rfl,place,held.weaken less,paid⟩

#print axioms embed
#print axioms close
#print axioms branch
#print axioms selection
end Makoto.S1.HostReserve.StaticBox.Lap.Nested.Layer
