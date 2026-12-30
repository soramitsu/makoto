import HostHeapReentrantBranch
import HostHeapLayerLoop

/-! The loop's next turn starts with strictly less driver fuel.
    A branch that stays inside a child through the horizon needs
    no invented return edge. -/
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
    {w : Static.St} {visit : Scan} {flag : Bool} {loc : Span}

theorem Reach.before {P : Post obs} (ran : j.path 1 tick k s at' m t)
    (kept : Kept s t) (tail : Reach j (n-1) at' m t P) : Reach j n tick k s P := by
  cases n
  · exact Reach.zero
  exact Reach.one ran kept tail

theorem repeated (head : Runs n j st l.head v)
    (tested : Static.operand j.p j.f v l.cond = some (.Bool,u))
    (body : Runs n j u l.body w) (closed : Static.Sub j.p j.f w st)
    (ready : Ready j st s) (depth : j.saved.length + 1 + d ≤ j.b.depth)
    (le : d ≤ n) (room : Room j tick s d) (first : Bool) (k : Spine Window) :
    Reach j d tick (.loop l .top first::k) s (Back j u k) := by
  induction d using Nat.strongRecOn generalizing tick s first with
  | ind d ih =>
    cases d
    · exact Reach.zero
    rename_i d
    have space : Room j (tick+1) s d := by
      simp only [Room] at room ⊢
      constructor <;> omega
    have start := Lap.top (tick := tick) (first := first) (k := k) (l := l) ready
      (by have := space.1;omega)
    have reached := close head (show d ≤ n by omega) ready (by omega)
      space (.loop l .head false::k)
    refine Reach.one start rfl (Reach.bind reached ?_)
    rintro i z _ input lt left ⟨rfl,live⟩
    obtain ⟨mid,q,_,names,typed,stable,step⟩ := Layer.choose (l := l) live tested z k
    have remaining : Room j z mid (d-i-1) := by
      simp only [Room,names] at left ⊢
      constructor <;> omega
    refine Reach.before step stable ?_
    cases q with
    | false => exact Reach.here remaining ⟨rfl,typed⟩
    | true =>
      have ran := close body (show d-i-1 ≤ n by omega) typed (by omega)
        remaining (.loop l .body false::k)
      refine Reach.bind ran ?_
      rintro h final _ last shorter paid ⟨rfl,post⟩
      refine Reach.before (Lap.back (k := k) (l := l) post) rfl ?_
      refine ih _ (by omega) (post.weaken closed) (by omega) (by omega) ?_ false
      simp only [Room] at paid ⊢
      constructor <;> omega

theorem loop {entry : Static.St} {flag : Bool} {loc : Span}
    (pre : Static.Sub j.p j.f entry st) (head : Runs n j st l.head v)
    (tested : Static.operand j.p j.f v l.cond = some (.Bool,u))
    (body : Runs n j u l.body w) (closed : Static.Sub j.p j.f w st) :
    Runs n j entry [instruction l flag loc] u := by
  intro s tick x k rest d le ready pos depth room
  cases d
  · exact Reach.zero
  rename_i d
  obtain ⟨y,found,after⟩ := Series.head pos
  simp only [Room] at room
  have start := enter (tick := tick) (k := k) found ready (by omega)
  have time : Room j (tick+1) s d := ⟨by omega,by omega⟩
  have run := repeated (l := l) head tested body closed (ready.weaken pre)
    (by omega : j.saved.length+1+d ≤ j.b.depth) (by omega) time true (.block y::k)
  refine Reach.one start rfl (Reach.bind run ?_)
  rintro i z _ t _ paid ⟨rfl,live⟩
  exact Reach.here paid ⟨y,rfl,after,live⟩

theorem checkedLoop {patience : Nat} (sub : Sound n j visit)
    (ok : infer j.p j.f visit l patience st = some (u,a)) :
    Runs n j st [instruction l flag loc] u := by
  obtain ⟨start,back,pre,tested,post⟩ := invariant (j := j) ok
  simp only [attempt,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists] at tested
  obtain ⟨_,_,head,_,_,guard,pass⟩ := tested
  split at pass <;> try contradiction
  rename_i eq
  cases eq
  simp only [Option.bind_eq_some_iff,Prod.exists,Option.pure_def,Option.some.injEq,
    Prod.mk.injEq] at pass
  obtain ⟨_,_,body,rfl,rfl,rfl⟩ := pass
  exact loop pre (sub head) guard (sub body) post

#print axioms repeated
#print axioms loop
#print axioms checkedLoop
end Makoto.S1.HostReserve.StaticBox.Lap.Nested.Reentrant
