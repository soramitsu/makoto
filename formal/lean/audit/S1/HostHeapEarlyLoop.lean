import HostHeapEarlySwitch
import HostHeapLayerLoop

/-! A head or body can return before the next guard. If the body
    cannot fall through, it contributes no new constraint on the
    loop entry state. The guard's false edge remains reachable. -/
namespace Makoto.S1.HostReserve.StaticBox.Lap.Nested.Early
open Layer (Kept)
open Schema Raw Full HostLive HostBox
open Across (point put path Cost)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def attempt (p : Schema.Program) (f : Func) (visit : Scan) (l : Raw.Loop)
    (st : Static.St) : Option (Static.St × Static.St) := do
  let some test ← visit st l.head | none
  let (.Bool,leave) ← Static.operand p f test l.cond | none
  let back ← visit leave l.body
  return (leave,back.getD st)

def infer (p : Schema.Program) (f : Func) (visit : Scan) (l : Raw.Loop) :
    Nat → Static.St → Option Static.St
  | 0,_ => none
  | k+1,st => do
    let (leave,back) ← attempt p f visit l st
    let joined ← Static.meet [st,back]
    if joined = st then return leave
    else infer p f visit l k joined

variable {obs : Obs} {j : Job obs} {st u v : Static.St} {k m h : Spine Window}
    {s t r : Memory obs} {tick at' n d i : Nat} {l : Raw.Loop}
    {a b : Option Static.St} {xs ys rest : Block} {x : Window}
    {visit : Scan} {flag : Bool} {loc : Span}

theorem invariant (ok : infer j.p j.f visit l n st = some u) :
    ∃ start back, Static.Sub j.p j.f st start ∧
      attempt j.p j.f visit l start = some (u,back) ∧ Static.Sub j.p j.f back start := by
  induction n generalizing st with
  | zero => contradiction
  | succ n ih =>
    simp only [infer,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists] at ok
    obtain ⟨leave,back,pass,joined,merge,rest⟩ := ok
    obtain ⟨_,one,sub⟩ := Static.met (p := j.p) (f := j.f) (xs := [st,back]) (x := st) (by simp)
    obtain ⟨_,two,post⟩ := Static.met (p := j.p) (f := j.f) (xs := [st,back]) (x := back) (by simp)
    cases Option.some.inj (merge.symm.trans one)
    cases Option.some.inj (merge.symm.trans two)
    split at rest
    · rename_i same
      cases Option.some.inj rest
      rw [same] at post
      exact ⟨st,back,.refl,pass,post⟩
    obtain ⟨start,endAt,next,good⟩ := ih rest
    exact ⟨start,endAt,sub.trans next,good⟩

theorem Reach.before {P : Post obs} (ran : j.path 1 tick k s at' m t)
    (kept : Kept s t) (tail : Reach j (n-1) at' m t P) : Reach j n tick k s P := by
  cases n
  · exact Reach.zero
  exact Reach.one ran kept tail

theorem repeated (head : Runs n j st l.head (some v))
    (tested : Static.operand j.p j.f v l.cond = some (.Bool,u))
    (body : Runs n j u l.body a) (closed : Static.Sub j.p j.f (a.getD st) st)
    (ready : Ready j st s) (depth : j.saved.length + 1 + d ≤ j.b.depth)
    (le : d ≤ n) (room : Room j tick s d) (first : Bool) (k : Spine Window) :
    Reach j d tick (.loop l .top first::k) s (Back j (some u) k) := by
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
    rintro i z _ input lt left ⟨rfl,_,eq,live⟩
    cases eq
    obtain ⟨mid,q,_,names,typed,stable,step⟩ := Layer.choose (l := l) live tested z k
    have remaining : Room j z mid (d-i-1) := by
      simp only [Room,names] at left ⊢
      constructor <;> omega
    refine Reach.before step stable ?_
    cases q with
    | false => exact Reach.here remaining ⟨rfl,_,rfl,typed⟩
    | true =>
      have ran := close body (show d-i-1 ≤ n by omega) typed (by omega)
        remaining (.loop l .body false::k)
      refine Reach.bind ran ?_
      rintro h final _ last shorter paid ⟨rfl,_,rfl,post⟩
      refine Reach.before (Lap.back (k := k) (l := l) post) rfl ?_
      refine ih _ (by omega) (post.weaken closed) (by omega) (by omega) ?_ false
      simp only [Room] at paid ⊢
      constructor <;> omega

theorem loop {entry : Static.St} {flag : Bool} {loc : Span}
    (pre : Static.Sub j.p j.f entry st) (head : Runs n j st l.head (some v))
    (tested : Static.operand j.p j.f v l.cond = some (.Bool,u))
    (body : Runs n j u l.body a) (closed : Static.Sub j.p j.f (a.getD st) st) :
    Runs n j entry [instruction l flag loc] (some u) := by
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
    (ok : infer j.p j.f visit l patience st = some u) :
    Runs n j st [instruction l flag loc] (some u) := by
  obtain ⟨start,back,pre,tested,post⟩ := invariant (j := j) ok
  simp only [attempt,Option.bind_eq_bind,Option.bind_eq_some_iff] at tested
  obtain ⟨_,head,act⟩ := tested
  split at act <;> try contradiction
  rename_i eq
  cases eq
  simp only [Option.bind_eq_some_iff,Prod.exists] at act
  obtain ⟨_,_,guard,pass⟩ := act
  split at pass <;> try contradiction
  rename_i eq
  cases eq
  simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at pass
  obtain ⟨_,body,rfl,rfl⟩ := pass
  exact loop pre (sub head) guard (sub body) post

#print axioms invariant
#print axioms repeated
#print axioms loop
#print axioms checkedLoop
end Makoto.S1.HostReserve.StaticBox.Lap.Nested.Early
