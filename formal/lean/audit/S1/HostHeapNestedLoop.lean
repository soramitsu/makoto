import HostHeapNestedBranch

/-! The loop rule applies to any already proved block semantics.
    Each true test restores the checked invariant. Visiting the top
    consumes one real transition, so the proof is independent of
    termination and of how often inner loops exit. -/
namespace Makoto.S1.HostReserve.StaticBox.Lap.Nested
open Schema Raw Full HostLive HostBox
open Across (point put path Cost)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def turnWork (a b : Bound) (n : Nat) := 1 + a.work n + b.work n

def loopCost (a b : Bound) : Bound :=
  ⟨fun n => 1 + n * turnWork a b n,max a.depth b.depth⟩

variable {obs : Obs} {j : Job obs} {st u v : Static.St} {k m h : Spine Window}
    {s t r : Memory obs} {tick at' n d extra : Nat} {l : Raw.Loop}
    {a b : Bound} {xs ys rest : Block} {x : Window}
    {w : Static.St}

theorem repeated (head : Runs j st l.head v a)
    (tested : Static.operand j.p j.f v l.cond = some (.Bool,u))
    (body : Runs j u l.body w b) (closed : Static.Sub j.p j.f w st)
    (ready : Ready j st s) (depth : j.saved.length + 1 + max a.depth b.depth ≤ j.b.depth)
    (horizon : d ≤ n) (room : Room j tick s (d * turnWork a b n + extra))
    (first : Bool) (k : Spine Window) :
    Reach j d tick (.loop l .top first::k) s (After j u k extra) := by
  induction d generalizing tick s first with
  | zero => exact Reach.zero
  | succ d ih =>
    rw [Nat.succ_mul] at room
    let rest := d * turnWork a b n + extra
    have space : Room j (tick+1) s (a.work n + (b.work n + rest)) := by
      simp only [rest,Room,turnWork] at room ⊢
      constructor <;> omega
    have start := Lap.top (tick := tick) (first := first) (k := k) (l := l) ready
      (by have := space.1;omega)
    have reached := close head ready (by omega) space (.loop l .head false::k)
    refine Reach.one start (Reach.bind (reached.shorter (show d ≤ n by omega)) ?_)
    rintro z _ input ⟨rfl,live,left⟩
    obtain ⟨mid,q,_,names,typed,step⟩ := Lap.choose (l := l) live tested z k
    have remaining : Room j z mid (b.work n + rest) := ⟨left.1,by rw [names];exact left.2⟩
    refine Reach.before step ?_
    cases q with
    | false =>
      have enough : Room j z mid extra := by
        simp only [rest,Room] at remaining ⊢
        constructor <;> omega
      exact Reach.here ⟨rfl,typed,enough⟩
    | true =>
      have ran := close body typed (by omega) remaining (.loop l .body false::k)
      refine Reach.bind (ran.shorter (show d ≤ n by omega)) ?_
      rintro final _ last ⟨rfl,post,paid⟩
      exact Reach.before (Lap.back (k := k) (l := l) post)
        (ih (post.weaken closed) (by omega) paid false)

theorem loop {entry : Static.St} {flag : Bool} {loc : Span}
    (pre : Static.Sub j.p j.f entry st) (head : Runs j st l.head v a)
    (tested : Static.operand j.p j.f v l.cond = some (.Bool,u))
    (body : Runs j u l.body w b) (closed : Static.Sub j.p j.f w st) :
    Runs j entry [instruction l flag loc] u (loopCost a b) := by
  intro s tick x k rest extra n ready pos depth room
  obtain ⟨y,found,after⟩ := Series.head pos
  simp only [loopCost,Room] at room
  have start := enter (tick := tick) (k := k) found ready (by omega)
  have time : Room j (tick+1) s (n * turnWork a b n + extra) := ⟨by omega,by omega⟩
  have run := repeated (l := l) head tested body closed (ready.weaken pre) depth
    (Nat.le_refl _) time true (.block y::k)
  refine Reach.before start (Reach.bind run ?_)
  rintro z _ t ⟨rfl,live,paid⟩
  exact Reach.here ⟨y,rfl,after,live,paid⟩

#print axioms repeated
#print axioms loop
end Makoto.S1.HostReserve.StaticBox.Lap.Nested
