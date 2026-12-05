import audit.NativeProof.ScalarSource
import audit.NativeProof.Logic
import audit.NativeProof.Kernel
import audit.NativeProof.WorklistFork

namespace NativeProof.ScalarDag
open ScalarSource
set_option maxHeartbeats 6000000

inductive SVal where | num (z : Int) | bool (b : Bool) | prop (b : Bool) deriving DecidableEq
inductive DVal where | num (r : Row) | bool (g : Formula) | prop (g : Formula)

def denote (xs : List Int) : DVal → SVal
  | .num r => .num (value r xs)
  | .bool g => .bool (g.truth xs)
  | .prop g => .prop (g.truth xs)

def kind : DVal → Kind | .num _ => .num | .bool _ => .bool | .prop _ => .prop
def row : DVal → Row | .num r => r | _ => fun _ => 0
def gate : DVal → Formula | .bool p | .prop p => p | _ => .constant false
def constant (z : Int) : Row | 0 => z | _+1 => 0
def plus (a b : Row) : Row := fun j => a j + b j
def times (k : Int) (a : Row) : Row := fun j => k * a j
def minus (a b : Row) : Row := plus a (times (-1) b)

theorem val_const (z : Int) (xs : List Int) : value (constant z) xs = z := by
  have h := dot_zero (constant z) 1 xs (by intro i hi _; cases i <;> simp_all [constant])
  simp [value,h,constant]
theorem val_plus (a b : Row) (xs : List Int) : value (plus a b) xs = value a xs + value b xs := by
  unfold value plus
  rw [dot_add]
  omega
theorem val_times (a : Row) (k : Int) (xs : List Int) : value (times k a) xs = k * value a xs := by
  unfold value times
  rw [dot_mul,Int.mul_add]
theorem val_minus (a b : Row) (xs : List Int) : value (minus a b) xs = value a xs - value b xs := by
  simp [minus,val_plus,val_times];omega

def flat (a : Row) (n : Nat) := (List.range n).all (fun j => a (j+1) == 0)

theorem flat_value (a : Row) (xs : List Int) (allZero : flat a xs.length = true) :
    value a xs = a 0 := by
  simp only [flat,List.all_eq_true,List.mem_range,beq_iff_eq] at allZero
  unfold value
  rw [dot_zero a 1 xs (by
    intro j hj within
    cases j with
    | zero => omega
    | succ j => exact allZero j (by omega)),Int.add_zero]

/-- Model the two production elementwise loops on successful checked i128
operations. Equal row widths are an invariant of the lowering context. -/
def getRow (xs : List Int) : Row := fun k => xs[k]?.getD 0

def mapChecked (op : Int → Option Int) : List Int → Option (List Int)
  | [] => some []
  | x::xs => do return (←op x)::(←mapChecked op xs)

def zipChecked (op : Int → Int → Option Int) : List Int → List Int → Option (List Int)
  | [], _ => some []
  | xs, [] => some xs
  | x::xs, y::ys => do return (← op x y)::(← zipChecked op xs ys)

def i128 (z : Int) := if -(2^127) ≤ z ∧ z < 2^127 then some z else none

theorem checked_scale (a out : List Int) (k : Int)
    (ok : mapChecked (fun x => i128 (x*k)) a = some out) :
    getRow out = times k (getRow a) := by
  induction a generalizing out with
  | nil => cases ok; funext i; simp [getRow,times]
  | cons x xs ih =>
    simp only [mapChecked,bind,Option.bind_eq_some_iff] at ok
    obtain ⟨v,hv,tl,ht,ret⟩ := ok
    have vEq : v=x*k := by unfold i128 at hv; split at hv <;> simp_all
    cases ret
    funext i
    cases i with
    | zero => simp [getRow,times,vEq,Int.mul_comm]
    | succ j => exact congrFun (ih _ ht) j

theorem checked_combine (a b out : List Int) (f : Int → Int → Int)
    (atZero : f 0 0=0) (same : a.length=b.length)
    (ok : zipChecked (fun x y => i128 (f x y)) a b=some out) :
    getRow out = fun j => f (getRow a j) (getRow b j) := by
  induction a generalizing b out with
  | nil =>
    cases b with
    | nil => cases ok; funext i; simp [getRow,atZero]
    | cons => simp at same
  | cons x xs ih =>
    cases b with
    | nil => simp at same
    | cons y ys =>
      simp only [zipChecked,bind,Option.bind_eq_some_iff] at ok
      obtain ⟨v,hv,tl,ht,ret⟩ := ok
      have vEq : v=f x y := by unfold i128 at hv; split at hv <;> simp_all
      cases ret
      funext i
      cases i with
      | zero => simp [getRow,vEq]
      | succ j => exact congrFun (ih _ _ (by simpa using same) ht) j

def factor (a b : Row) : Factor → Int | .leftHead => a 0 | .rightHead => b 0 | .literal n => n
def num (a b : Row) : Num → Row
  | .left => a | .right => b | .add x y => plus (num a b x) (num a b y)
  | .sub x y => minus (num a b x) (num a b y)
  | .scale k x => times (factor a b k) (num a b x)
def form (a b : DVal) : Gate → Formula
  | .left => gate a | .right => gate b | .nonnegative r => .atom (num (row a) (row b) r)
  | .neg x => .neg (form a b x) | .both x y => .both (form a b x) (form a b y)
  | .either x y => .either (form a b x) (form a b y) | .iff x y => .iff (form a b x) (form a b y)
def instruction (a b : DVal) : Code → Option DVal
  | .reject => none | .num n => some (.num (num (row a) (row b) n))
  | .prop p => some (.prop (form a b p)) | .bool p => some (.bool (form a b p))
abbrev Table := Op → Kind → Kind → Bool → Bool → Code
def lower (table : Table) (n : Nat) (op : Op) (a b : DVal) :=
  instruction a b (table op (kind a) (kind b) (flat (row a) n) (flat (row b) n))

/-- Source interpretation of integer, Boolean and proposition operators,
independent of the extracted formulas used by their successful lowering. -/
def math : Op → SVal → SVal → Option SVal
  | .add,.num a,.num b => some (.num (a+b))
  | .sub,.num a,.num b => some (.num (a-b))
  | .mul,.num a,.num b => some (.num (a*b))
  | .eq,.num a,.num b => some (.prop (a==b))
  | .ne,.num a,.num b => some (.prop (a != b))
  | .lt,.num a,.num b => some (.prop (decide (a<b)))
  | .le,.num a,.num b => some (.prop (decide (a≤b)))
  | .gt,.num a,.num b => some (.prop (decide (a>b)))
  | .ge,.num a,.num b => some (.prop (decide (a≥b)))
  | .eq,.bool a,.bool b => some (.prop (a==b)) | .ne,.bool a,.bool b => some (.prop (a != b))
  | .and,.prop a,.prop b => some (.prop (a&&b)) | .or,.prop a,.prop b => some (.prop (a||b))
  | .imp,.prop a,.prop b => some (.prop (!a||b)) | .iff,.prop a,.prop b => some (.prop (a==b))
  | _,_,_ => none

theorem binary_sound (a b result : DVal) (op : Op) (xs : List Int)
    (ok : lower actual xs.length op a b = some result) :
    math op (denote xs a) (denote xs b) = some (denote xs result) := by
  cases a <;> cases b <;> cases op
  case num.num.mul a b =>
    cases ha : flat a xs.length <;> cases hb : flat b xs.length <;>
      simp [lower,kind,row,ha,hb,actual,instruction,num,factor] at ok
    all_goals subst result
    all_goals simp only [math,denote,val_times,Option.some.injEq,SVal.num.injEq]
    all_goals first | rw [flat_value a xs ha] | rw [flat_value b xs hb,Int.mul_comm]
  all_goals simp only [lower,kind,actual,instruction,row,num,form,gate,factor,Option.some.injEq] at ok
  all_goals first | contradiction | subst result
  all_goals simp [math,denote,Formula.truth,val_times,val_minus,val_plus]
  all_goals grind

end NativeProof.ScalarDag
