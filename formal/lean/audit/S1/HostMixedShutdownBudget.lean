import RawRun

/-! Bound the actual worker syntax at the five loop sites.
    A loop guard can run one more time than its body.
    At a lock the callback must have 26 spare ticks after
    charging the instruction. Normal calls need no extra reserve. -/
namespace Makoto.S1.Raw.EchoBudget
open Schema
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def rounds : Nat := 1000000
def bytes : Nat := 4096

def limit : Nat → Nat → Option Nat
  | 7,3 => some rounds
  | 7,22 | 5,1 | 6,4 | 20,1 => some bytes
  | _,_ => none

def cost (k head body : Nat) := (k+1) * (1+head+body)
def callCost (locked : Bool) (n : Nat) := if locked then max 26 n else n

mutual
inductive Code (p : Program) : Nat → Block → Nat → Nat → Prop where
  | nil {i d} : Code p i [] 0 d
  | cons {i d x xs n m}
      (head : ∀ a, Fits p i (plan p a x) n d)
      (tail : Code p i xs m d) : Code p i (x::xs) (1+n+m) d

inductive Fits (p : Program) : Nat → Op → Nat → Nat → Prop where
  | next {i d n} : Fits p i .next n d
  | switch {i d n} : Fits p i .switch n d
  | stop {i d n why} (time : why ≠ Trap.steps) (depth : why ≠ Trap.depth) :
      Fits p i (.fault why) n d
  | jump {i d n} : Fits p i (.jump 0 true) n d
  | ret {i d n} : Fits p i .ret n d
  | enter {i d n m xs} (body : Code p i xs m d) (enough : m ≤ n) :
      Fits p i (.enter xs) n d
  | loop {i d h b k l} (bound : limit i l.site = some k)
      (head : Code p i l.head h d) (body : Code p i l.body b d) :
      Fits p i (.loop l) (cost k h b) d
  | call {i d n j locked fold xs}
      (body : Code p j xs n d) (depth : locked = true → 1 ≤ d) :
      Fits p i (.call j locked fold xs) (callCost locked n) (d+1)
end

variable {p : Program} {fid n m i j k d s work carry : Nat}
    {op : Op} {code tail : Block} {stmt : Stmt} {l : Loop}
    {a : Advice} {b : Budget} {c : Config Block} {f : Frame Block}
    {xs ys : Spine Block} {ns : List Nat} {more : List (List Nat)}

theorem oneMore : cost (k+1) n m = cost k n m + (1+n+m) := by
  unfold cost
  rw [Nat.succ_mul (k+1)]

theorem top : cost k n m = 1+n+m + k*(1+n+m) := by
  unfold cost
  rw [Nat.succ_mul k,Nat.add_comm]

theorem callRoom {locked : Bool} : n ≤ callCost locked n := by
  cases locked
  · exact Nat.le_refl _
  exact Nat.le_max_right _ _

theorem lockRoom : 26 ≤ callCost true n := Nat.le_max_left _ _

#print axioms oneMore
#print axioms top
#print axioms callRoom
#print axioms lockRoom
end Makoto.S1.Raw.EchoBudget
