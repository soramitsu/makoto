import SignedScaleSyntax
import Instructions

/-! Execute the signed slots with checked i64 instructions. Every
iteration needs a product and a sum before the decrement. The result
is the initial bias plus the factor times the triangular number. -/
namespace Makoto.S1.SignedScale

def body (s : Frame) : Except Fault Frame := do
  let t ← execute ⟨5,4⟩ s (.bind 6 (.binary .mul (.copy 3) (.copy 1)))
  let u ← execute ⟨5,5⟩ t (.bind 7 (.binary .add (.copy 6) (.copy 4)))
  let v ← execute ⟨5,6⟩ u (.assign ⟨4,[]⟩ (.copy 7))
  let w ← execute ⟨5,7⟩ v (.bind 8 (.binary .sub (.copy 3) (.const (.num .i64 1))))
  execute ⟨5,8⟩ w (.assign ⟨3,[]⟩ (.copy 8))

def countdown : Nat → Frame → Except Fault Value
  | 0,_ => .error ((⟨5,2⟩ : Site).fault "fuel")
  | fuel+1,s => do
    let t ← execute ⟨5,3⟩ s (.bind 5 (.binary .gt (.copy 3) (.const (.num .i64 0))))
    let (.scalar (.flag take),_) ← need ⟨5,2⟩ (operand t (.copy 5))
      | throw ((⟨5,2⟩ : Site).fault "invalid-frame")
    if take then countdown fuel (← body t)
    else return (← need ⟨5,9⟩ (operand t (.copy 4))).1

def run (fuel : Nat) (s : Frame) : Except Fault Value := do
  let t ← execute ⟨5,0⟩ s (.bind 3 (.use (.copy 0)))
  let u ← execute ⟨5,1⟩ t (.bind 4 (.use (.copy 2)))
  countdown fuel u

def triangular : Nat → Int
  | 0 => 0
  | n+1 => (n+1 : Nat) + triangular n

def put (s : Frame) (i : Nat) (n : Int) := setSlot s i (some (.num .i64 n))

variable {s : Frame} {n y f : Int} {q : Shape} {i : Nat}

private theorem copied (h : s i = some (.num .i64 n)) :
    operand s (.copy i) = some (.num .i64 n,s) := by
  simp [operand,readSlot,h,Value.num,Value.allowed,guard]

private theorem stored (site dst : Nat) (h : s i = some (.num .i64 n)) :
    execute ⟨5,site⟩ s (.assign ⟨dst,[]⟩ (.copy i)) = .ok (put s dst n) := by
  simp only [execute,copied h,need,Bind.bind,Except.bind]
  rfl

private theorem bind (site dst : Nat) (h : s i = some (.num .i64 n)) :
    execute ⟨5,site⟩ s (.bind dst (.use (.copy i))) = .ok (put s dst n) := by
  simp only [execute,eval,copied h,need,Bind.bind,Except.bind]
  rfl

private theorem multiply (count : s 3 = some (.num .i64 n))
    (factor : s 1 = some (.num .i64 f)) (fit : Word (n*f)) :
    execute ⟨5,4⟩ s (.bind 6 (.binary .mul (.copy 3) (.copy 1))) = .ok (put s 6 (n*f)) := by
  simp only [execute,eval,copied count,copied factor,need,Bind.bind,Except.bind]
  change (do
    let (x,t) ← (do
      let z ← checked ⟨5,4⟩ .i64 (n*f)
      pure (Value.scalar z,s))
    pure (setSlot t 6 (some x))) = _
  rw [checked,if_pos (show Ty.i64.Fits (n*f) from fit)]
  rfl

private theorem plus (mul : s 6 = some (.num .i64 n)) (acc : s 4 = some (.num .i64 y))
    (fit : Word (n+y)) :
    execute ⟨5,5⟩ s (.bind 7 (.binary .add (.copy 6) (.copy 4))) = .ok (put s 7 (n+y)) := by
  simp only [execute,eval,copied mul,copied acc,need,Bind.bind,Except.bind]
  change (do
    let (x,t) ← (do
      let z ← checked ⟨5,5⟩ .i64 (n+y)
      pure (Value.scalar z,s))
    pure (setSlot t 7 (some x))) = _
  rw [checked,if_pos (show Ty.i64.Fits (n+y) from fit)]
  rfl

private theorem decrement (count : s 3 = some (.num .i64 n)) (fit : Word (n-1)) :
    execute ⟨5,7⟩ s (.bind 8 (.binary .sub (.copy 3) (.const (.num .i64 1)))) =
      .ok (put s 8 (n-1)) := by
  have c : operand s (.const (.num .i64 1)) = some (.num .i64 1,s) := by rfl
  simp only [execute,eval,copied count,c,need,Bind.bind,Except.bind]
  change (do
    let (x,t) ← (do
      let z ← checked ⟨5,7⟩ .i64 (n-1)
      pure (Value.scalar z,s))
    pure (setSlot t 8 (some x))) = _
  rw [checked,if_pos (show Ty.i64.Fits (n-1) from fit)]
  rfl

structure At (s : Frame) (n f y : Int) : Prop where
  count : s 3 = some (.num .i64 n)
  factor : s 1 = some (.num .i64 f)
  acc : s 4 = some (.num .i64 y)

theorem body_ok (state : At s n f y) (ok : q.Step n f y) :
    ∃ t, body s = .ok t ∧ At t (n-1) f (n*f+y) := by
  let u := put s 6 (n*f)
  let v := put u 7 (n*f+y)
  let w := put v 4 (n*f+y)
  let t := put w 8 (n-1)
  refine ⟨put t 3 (n-1),?_,rfl,state.factor,rfl⟩
  have a := plus (s := u) (n := n*f) rfl state.acc ok.2.1
  have b := stored (s := v) (i := 7) (n := n*f+y) 6 4 rfl
  have c := decrement (s := w) state.count ok.2.2.1
  have d := stored (s := t) (i := 8) (n := n-1) 8 3 rfl
  dsimp only [u,v,w,t] at a b c d
  simp only [body,multiply state.count state.factor ok.1,a,b,c,d,Bind.bind,Except.bind]
  rfl

def test (s : Frame) (n : Int) := setSlot s 5 (some (.scalar (.flag (decide (n > 0)))))

private theorem compare (count : s 3 = some (.num .i64 n)) :
    execute ⟨5,3⟩ s (.bind 5 (.binary .gt (.copy 3) (.const (.num .i64 0)))) = .ok (test s n) := by
  simp only [execute,eval,copied count,need,Bind.bind,Except.bind]
  rfl

private theorem flag (s : Frame) (n : Int) : operand (test s n) (.copy 5) =
    some (.scalar (.flag (decide (n > 0))),test s n) := by rfl

theorem countdown_ok (safe : q.Safe) (factor : q.Factor f) (count : Nat)
    (state : At s count f y) (inv : q.Inv count y) (fits : Word y) :
    let z := triangular count * f + y
    (∀ fuel, count < fuel → countdown fuel s = .ok (.num .i64 z)) ∧ Word z ∧ q.Post z := by
  induction count generalizing s y with
  | zero =>
    have get := copied (s := test s 0) (i := 4) (n := y) state.acc
    simp only [triangular,Int.zero_mul,Int.zero_add,Int.natCast_zero] at *
    refine ⟨?_,fits,safe.finish y inv fits⟩
    rintro (_|fuel) room
    · omega
    simp only [countdown,compare state.count,flag,get,need,Bind.bind,Except.bind]
    rfl
  | succ n ih =>
    let k : Int := ↑(n+1 : Nat)
    have cur : At (test s k) k f y := ⟨state.count,state.factor,state.acc⟩
    have pos : 0 < k := by unfold k; omega
    have ok := safe.advance k f y factor inv fits pos
    obtain ⟨t,done,next⟩ := body_ok cur ok
    have dec : k-1 = n := by unfold k; omega
    obtain ⟨_,fit,_,step⟩ := ok
    rw [dec] at next step
    obtain ⟨result,word,post⟩ := ih next step fit
    have same : triangular (n+1) * f + y = triangular n * f + (k*f+y) := by
      rw [triangular,Int.add_mul,Int.add_comm (k*f),Int.add_assoc]
    dsimp only
    rw [same]
    refine ⟨?_,word,post⟩
    rintro (_|fuel) room
    · omega
    have count : s 3 = some (.num .i64 k) := state.count
    simp only [countdown,compare count,flag,need,Bind.bind,Except.bind,
      decide_eq_true pos,if_true,done]
    exact result fuel (by omega)

def Shape.Correct (q : Shape) :=
  ∀ (n : Nat) (f b : Int), q.Input n f b → ∀ (s : Frame),
    s 0 = some (.num .i64 n) → s 1 = some (.num .i64 f) → s 2 = some (.num .i64 b) →
    let z := triangular n * f + b
    (∀ fuel, n < fuel → run fuel s = .ok (.num .i64 z)) ∧ Word z ∧ q.Post z

theorem Shape.correct (bound : q.Bounded) (safe : q.Safe) : q.Correct := by
  intro n f b pre s seed factor bias
  let t := put s 3 n
  let u := put t 4 b
  have init : At u n f b := ⟨rfl,factor,rfl⟩
  obtain ⟨_,_,fits,inv⟩ := input_bounds bound pre
  obtain ⟨exec,ok⟩ := countdown_ok safe pre.2.2.1 n init inv fits
  refine ⟨?_,ok⟩
  intro fuel room
  have save := bind (s := t) (i := 2) (n := b) 1 4 bias
  unfold t at save
  simp only [run,bind 0 3 seed,save,Bind.bind,Except.bind]
  exact exec fuel room

end Makoto.S1.SignedScale
