import HostHeapEarlyPath

/-! An arm that leaves the function has no continuation state.
    Compute the common state only from arms that fall through. -/
namespace Makoto.S1.HostReserve.StaticBox.Lap.Nested.Early
open Layer (Kept)
open Schema Raw Full HostLive HostBox
open Across (point put path Cost)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

abbrev Scan := Static.St → Block → Option (Option Static.St)

def Sound {obs : Obs} (n : Nat) (j : Job obs) (visit : Scan) :=
  ∀ {st code a}, visit st code = some a → Runs n j st code a

def merge (all : List (Option Static.St)) := Static.meet (all.filterMap id)

variable {obs : Obs} {j : Job obs} {st u v : Static.St} {k m h : Spine Window}
    {s t r : Memory obs} {tick at' n d i : Nat} {l : Raw.Loop}
    {a b : Option Static.St} {xs ys rest : Block} {x : Window}

theorem Fits.weaken {all : List (Option Static.St)}
    (ok : Fits j a s) (mem : a ∈ all) : Fits j (merge all) s := by
  obtain ⟨v,rfl,live⟩ := ok
  have inside : v ∈ all.filterMap id := List.mem_filterMap.mpr ⟨_,mem,rfl⟩
  obtain ⟨w,eq,sub⟩ := Static.met (p := j.p) (f := j.f) inside
  exact ⟨w,eq,live.weaken sub⟩

theorem embed {draws : Nat} (old : Across.Runs j.p j.f st xs u ⟨1,draws,0⟩)
    (price : draws ≤ 1) : Runs n j st xs (some u) := by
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
  refine Reach.one ran.live rfl (Reach.here ?_ ⟨y,rfl,place,u,rfl,live⟩)
  change tick + 1 + d ≤ j.b.steps ∧ d ≤ ids.length
  constructor <;> omega

theorem branch {cond : Schema.Operand} {site : Nat} {loc : Span}
    (quiet : Calls.gentle j.f (.If cond xs ys) = true)
    (tested : Static.operand j.p j.f st cond = some (.Bool,u))
    (left : Runs n j u xs a) (right : Runs n j u ys b) :
    Runs n j st [⟨.If cond xs ys,site,loc⟩] (merge [a,b]) := by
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
  refine Reach.one start rfl ?_
  cases q with
  | true =>
    have enough : Room j (tick+1) mid d :=
      ⟨by omega,by change _ ≤ s.stock.length;omega⟩
    refine Reach.bind (close left (by omega : d ≤ n) live (by omega) enough (.block y::k)) ?_
    rintro i z h r _ space ⟨rfl,ok⟩
    exact Reach.here space ⟨y,rfl,place,ok.weaken (by simp)⟩
  | false =>
    have enough : Room j (tick+1) mid d :=
      ⟨by omega,by change _ ≤ s.stock.length;omega⟩
    refine Reach.bind (close right (by omega : d ≤ n) live (by omega) enough (.block y::k)) ?_
    rintro i z h r _ space ⟨rfl,ok⟩
    exact Reach.here space ⟨y,rfl,place,ok.weaken (by simp)⟩

#print axioms Fits.weaken
#print axioms embed
#print axioms branch
end Makoto.S1.HostReserve.StaticBox.Lap.Nested.Early
