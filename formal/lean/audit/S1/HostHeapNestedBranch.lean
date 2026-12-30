import HostHeapNestedPath

/-! Reuse the straight-line, switch and user-call rules at any
    nesting depth. A completed sub-block consumes its pop before
    handing control back to the enclosing statement. -/
namespace Makoto.S1.HostReserve.StaticBox.Lap.Nested
open Schema Raw Full HostLive HostBox
open Across (point put path Cost)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable {obs : Obs} {j : Job obs} {st u v : Static.St} {k m h : Spine Window}
    {s t r : Memory obs} {tick at' n d extra : Nat} {l : Raw.Loop}
    {a b : Bound} {xs ys rest : Block} {x : Window}

def atom (cost : Cost) : Bound := ⟨fun _ => cost.ticks,cost.extra⟩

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
  refine ⟨m,tick+c,.block y::k,put s d ids out,ran,fun _ =>
    ⟨y,rfl,place,live,by omega,?_⟩⟩
  change extra ≤ ids.length
  omega

def After (j : Job obs) (u : Static.St) (k : Spine Window) (extra : Nat) : Post obs :=
  fun z h r => h = k ∧ Ready j u r ∧ Room j z r extra

theorem close (run : Runs j st xs u a) (ready : Ready j st s)
    (depth : j.saved.length + 1 + a.depth ≤ j.b.depth)
    (room : Room j tick s (a.work n + extra)) (k : Spine Window) :
    Reach j n tick (.block (machine.start xs)::k) s (After j u k extra) := by
  have start : machine.rest (machine.start xs) = xs ++ [] := by
    rw [List.append_nil];exact machine.init _
  refine Reach.bind (run ready start depth room) ?_
  rintro z h r ⟨y,rfl,done,live,enough⟩
  exact Reach.before (Lap.pop (k := k) done live) (Reach.here ⟨rfl,live,enough⟩)

def branches (a b : Bound) : Bound :=
  ⟨fun n => 1 + max (a.work n) (b.work n),max a.depth b.depth⟩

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
  refine Reach.before start ?_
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

#print axioms embed
#print axioms close
#print axioms branch
end Makoto.S1.HostReserve.StaticBox.Lap.Nested
