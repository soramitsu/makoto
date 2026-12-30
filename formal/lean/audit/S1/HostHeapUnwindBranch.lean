import HostHeapUnwindPath

/-! A local jump consumes one tick and follows the actual interpreter
    target. A conditional joins only its ordinary paths and retains
    pending jumps from either branch. -/
namespace Makoto.S1.HostReserve.StaticBox.Lap.Nested.Unwind
open Early (Fits Exits Back)
open Schema Raw Full HostLive HostBox
open Across (point put path Cost)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def op (leave : Bool) (depth : Nat) : StmtKind :=
  if leave then .Break depth else .Continue depth

def merged (all : List Static.Out) : Static.Out :=
  ⟨Early.merge (all.map (·.next)),all.flatMap (·.exits)⟩

variable {obs : Obs} {j : Job obs} {st u v : Static.St} {k m h : Spine Window}
    {s t r : Memory obs} {tick at' n d i : Nat} {l : Raw.Loop}
    {a b : Static.Out} {xs ys rest : Block} {x : Window}

theorem jump {site : Nat} {loc : Span} (leave : Bool) (depth : Nat) :
    Runs n j st [⟨op leave depth,site,loc⟩] ⟨none,[(leave,depth,st)]⟩ := by
  intro s tick x k rest d _ live pos _ room
  obtain ⟨y,found,_⟩ := Series.head pos
  refine Early.Reach.here room (.inl ⟨leave,depth,st,by simp,live,?_⟩)
  intro target eq time
  apply advance (mark := if leave then .brk else .cont) (a := {}) live
  · rw [effectAt,found]
    cases leave
    · change HostBox.ordinary s (Machine.ordinary s.host
        (Calls.perform j.p s.host.calls (.Continue depth))) = _
      simp only [Calls.perform,live.frame.active,must,bind,Except.bind]
      rfl
    change HostBox.ordinary s (Machine.ordinary s.host
      (Calls.perform j.p s.host.calls (.Break depth))) = _
    simp only [Calls.perform,live.frame.active,must,bind,Except.bind]
    rfl
  rw [Static.fetched' (k := k) rfl found time rfl]
  cases leave <;> simp [op,Raw.plan,Raw.act,Raw.unwind,eq,Job.cfg,Raw.moving] <;> rfl

theorem joined {all : List Static.Out} (mem : a ∈ all) (place : machine.rest x = rest)
    (post : Result j a (.block x::k) (Back j a.next (.block x::k)) tick m s) :
    Result j (merged all) k (Exits j (merged all).next k rest) tick m s := by
  rcases post with go|⟨rfl,ready⟩
  · exact .inl (go.skip.sub fun _ h => List.mem_flatMap.mpr ⟨_,mem,h⟩)
  exact .inr ⟨x,rfl,place,ready.weaken (List.mem_map.mpr ⟨_,mem,rfl⟩)⟩

theorem branch {cond : Schema.Operand} {site : Nat} {loc : Span}
    (quiet : Calls.gentle j.f (.If cond xs ys) = true)
    (tested : Static.operand j.p j.f st cond = some (.Bool,u))
    (left : Runs n j u xs a) (right : Runs n j u ys b) :
    Runs n j st [⟨.If cond xs ys,site,loc⟩] (merged [a,b]) := by
  intro s tick x k rest d le ready pos depth room
  cases d
  · exact Early.Reach.zero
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
  refine Early.Reach.one start rfl ?_
  cases q with
  | true =>
    have enough : Room j (tick+1) mid d :=
      ⟨by omega,by change _ ≤ s.stock.length;omega⟩
    refine Early.Reach.bind (close left (by omega : d ≤ n) live (by omega) enough (.block y::k)) ?_
    intro i z h r _ space post
    exact Early.Reach.here space (joined (by simp) place post)
  | false =>
    have enough : Room j (tick+1) mid d :=
      ⟨by omega,by change _ ≤ s.stock.length;omega⟩
    refine Early.Reach.bind (close right (by omega : d ≤ n) live (by omega) enough (.block y::k)) ?_
    intro i z h r _ space post
    exact Early.Reach.here space (joined (by simp) place post)

#print axioms jump
#print axioms joined
#print axioms branch
end Makoto.S1.HostReserve.StaticBox.Lap.Nested.Unwind
