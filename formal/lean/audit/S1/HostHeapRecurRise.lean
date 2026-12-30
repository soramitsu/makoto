import HostHeapRecurDive

/-! A child at either return instruction resumes the actual saved
    caller. The destination is slot 4 of that caller. Its next instruction
    is the return used by the enclosing invocation. -/
namespace Makoto.S1.HostReserve.VC.Recur
open Schema Raw Full HostLive HostBox
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192

open Count (num ty resultTy Pool site readNum readBit writeSlot fitsNum numberLive free grantValue)


variable {j : Job} {h : Header} {s : Scope} {r u : Pool} {i id t : Nat}
    {finish : Point → Prop} {ids : List Nat}

theorem ending (h : Header) (i : Nat) :
    ∃ w k y pos loc, h.atEnd i = Cont.block w :: k ∧
      machine.fetch w = some (⟨retOp i,pos,loc⟩,y) := by
  cases i with
  | zero => exact ⟨⟨h.code,2⟩,[],⟨h.code,3⟩,7,h.base,rfl,rfl⟩
  | succ _ => exact ⟨⟨h.body,4⟩,h.outer 2,⟨h.body,5⟩,6,h.answer,rfl,rfl⟩

theorem rise (ok : Layout j.p j.f h) (saved : s.Valid j.p)
    (bound : i+1 < 2^64) (room : t < j.b.steps) (space : 0 < s.room)
    (after : finish (stop h s (t+1) (restored r u) (i+1))) :
    j.Prefix (stop h (s.push h r i) t u i) 1 finish := by
  obtain ⟨w,k,y,pos,loc,stack,found⟩ := ending h i
  unfold stop
  rw [stack]
  apply instruction (op := retOp i) (siteId := pos) (span := loc)
    (y := y) (a := {}) (m := .ret) (d := s.cfg h (t+1) (h.atEnd (i+1)))
    (out := fun _ => completed s h (restored r u) (i+1))
    found room rfl (fun _ _ => returned ok space) _
    (fun _ => endShape ok saved bound) (fun _ => here after)
  have ret : Raw.plan j.p {} ⟨retOp i,pos,loc⟩ = .ret := by cases i <;> rfl
  rw [ret]
  rfl

structure Work (j : Job) where
  s : Scope
  r : Pool
  t : Nat
  n : Nat
  valid : s.Valid j.p
  bound : n < 2^64
  space : n ≤ s.room
  stock : n ≤ r.stock.length
  time : t+7*n+3 ≤ j.b.steps
  depth : s.frames.length+n < j.b.depth

def Work.source (h : Header) (a : Work j) := start h a.s a.t a.r a.n
def Work.cost (a : Work j) := 7*a.n+3
def Work.complete (h : Header) (a : Work j) (z : Point) : Prop :=
  ∃ u : Pool, u.cursor = a.r.cursor+a.n ∧ z = stop h a.s (a.t+7*a.n+2) u a.n

theorem bottom (ok : Layout j.p j.f h) (a : Work j) (zero : a.n = 0) :
    j.Prefix (Work.source h a) a.cost (Work.complete h a) := by
  intro left k
  have time := a.time
  unfold Work.source Work.cost
  rw [zero]
  apply base ok a.valid (by omega)
  rintro y rfl
  exact k _ ⟨a.r,by rw [zero] <;> rfl,by rw [zero] <;> rfl⟩

theorem recursive (ok : Layout j.p j.f h) (a : Work j) (pos : 0 < a.n) :
    Descent j (Work.source h) (Work.complete h) Work.n Work.cost a := by
  obtain ⟨s,r,t,n,saved,bound,space,stock,time,depth⟩ := a
  change 0 < n at pos
  cases n with
  | zero => omega
  | succ i =>
    obtain ⟨id,ids,order⟩ : ∃ id ids, r.stock = id::ids := by
      cases hx : r.stock with
      | nil => simp [hx] at stock
      | cons => exact ⟨_,_,rfl⟩
    refine ⟨6,by simp [Work.cost];omega,?_⟩
    apply down (t := t) ok saved bound order (by omega) (by omega) (by omega)
    intro grant
    let u := r.done id grant
    let child : Work j :=
      ⟨s.push h u i,childPool u,t+6,i,pushed ok saved bound,by omega,
        by change i ≤ s.room-1; omega,Count.remaining order stock grant,
        by omega,by change (s.frames.length+1)+i < _;omega⟩
    refine ⟨child,1,rfl,Nat.lt_succ_self _,?_,?_⟩
    · change 6+(7*i+3)+1 = 7*(i+1)+3
      omega
    rintro _ ⟨v,draws,rfl⟩
    apply rise ok saved bound (by change t+6+7*i+2 < _; omega) (by omega)
    refine ⟨restored u v,?_,?_⟩
    · change v.cursor = r.cursor+1+i at draws
      change v.cursor = r.cursor+(i+1)
      omega
    · change stop h s (t+6+7*i+2+1) (restored u v) (i+1) =
        stop h s (t+7*(i+1)+2) (restored u v) (i+1)
      rw [show t+6+7*i+2+1 = t+7*(i+1)+2 by omega]

theorem countdown (ok : Layout j.p j.f h) (a : Work j) :
    j.Prefix (Work.source h a) a.cost (Work.complete h a) :=
  recursion (height := Work.n) (bottom ok) (recursive ok) a

#print axioms ending
#print axioms rise
#print axioms bottom
#print axioms recursive
#print axioms countdown

end Makoto.S1.HostReserve.VC.Recur
