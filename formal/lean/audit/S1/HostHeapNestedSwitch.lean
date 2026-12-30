import HostHeapNestedArms

/-! An arm can contain loops. Use the bound at this horizon to
    select the real arm and rejoin the continuation on completion. -/
namespace Makoto.S1.HostReserve.StaticBox.Lap.Nested
open Schema Raw Full HostLive HostBox
open Across (point put path Cost)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable {obs : Obs} {j : Job obs} {st u v : Static.St} {k m h : Spine Window}
    {s t r : Memory obs} {tick at' n d extra : Nat} {l : Raw.Loop}
    {a b : Bound} {xs ys rest : Block} {x : Window}
    {visit : Scan} {op : Schema.Operand} {choices : List SwitchArm}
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
  refine Reach.before enter (Reach.bind (close (sub scan) live (by omega) enough (.block y::k)) ?_)
  rintro z _ t ⟨rfl,held,paid⟩
  exact Reach.here ⟨y,rfl,place,held.weaken less,paid⟩

#print axioms selection
end Makoto.S1.HostReserve.StaticBox.Lap.Nested
