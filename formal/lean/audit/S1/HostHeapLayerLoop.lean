import HostHeapLayerBranch

/-! Re-enter only when both the head and the body return to their
    caller. A path stopped in a nested call is already sufficient
    for a shorter horizon. The guard itself preserves caller data. -/
namespace Makoto.S1.HostReserve.StaticBox.Lap.Nested.Layer
open Schema Raw Full HostLive HostBox
open Across (point put path Cost)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable {obs : Obs} {j : Job obs} {st u v : Static.St} {k m h : Spine Window}
    {s t r : Memory obs} {tick at' n d extra : Nat} {l : Raw.Loop}
    {a b : Bound} {xs ys rest : Block} {x : Window}
    {w : Static.St} {visit : Scan} {flag : Bool} {loc : Span}

theorem choose (ok : Ready j st s) (check : Static.operand j.p j.f st l.cond = some (.Bool,u))
    (tick : Nat) (k : Spine Window) :
    ∃ (t : Memory obs) (q : Bool), t.next = s.next ∧ t.stock = s.stock ∧ Ready j u t ∧ Kept s t ∧
      j.path 1 tick (.loop l .head false::k) s tick (next l k q) t := by
  obtain ⟨q,out,ran,model⟩ := Static.branchOk ok.frame.model check
  have post := ok.frame.put (Calls.declaredParts ok.declared).2.1 model (ok.frame.tickets.branch ran)
  have fixed : Calls.Fixed j.p j.f s.host.calls.live.store out :=
    fun _ _ _ _ => Calls.insideStays (f := j.f) (k := .If l.cond [] [])
      (d := {data := out,advice := {condition := q}}) (by simp [Calls.whole]) ran
  have frame := ok.write post fixed 0 s.stock
  refine ⟨put s 0 s.stock out,q,rfl,rfl,frame,rfl,?_⟩
  apply advance (mark := if q then .enter else .next) (a := {condition := q}) frame
  · change HostBox.ordinary s ((Machine.engine obs).branch
      ⟨s.host.calls,s.host.world,s.host.tape⟩ l.cond) = _
    simp only [Machine.engine,Calls.branch,Calls.condStill check,ran]
    rfl
  cases q <;> rfl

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
    refine Reach.one start rfl (Reach.bind (reached.shorter (show d ≤ n by omega)) ?_)
    rintro z _ input ⟨rfl,live,left⟩
    obtain ⟨mid,q,_,names,typed,stable,step⟩ := choose (l := l) live tested z k
    have remaining : Room j z mid (b.work n + rest) := ⟨left.1,by rw [names];exact left.2⟩
    refine Reach.before step stable ?_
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
      exact Reach.before (Lap.back (k := k) (l := l) post) rfl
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
  refine Reach.before start rfl (Reach.bind run ?_)
  rintro z _ t ⟨rfl,live,paid⟩
  exact Reach.here ⟨y,rfl,after,live,paid⟩

theorem checkedLoop (sub : Sound j visit)
    (ok : infer j.p j.f visit l n st = some (u,a)) :
    Runs j st [instruction l flag loc] u a := by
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

#print axioms choose
#print axioms repeated
#print axioms loop
#print axioms checkedLoop
end Makoto.S1.HostReserve.StaticBox.Lap.Nested.Layer
