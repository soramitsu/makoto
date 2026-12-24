import InnerBuiltinRows
import InnerMasks
namespace NiuePay.InnerReplies
open ExecutionWrites ExecutionOperands OperandMachine OperandEntry ExecutionReplies
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
noncomputable section

deriving instance DecidableEq for Field, Binary, Expr

def state (r : Registers) := environment sail false r
def read (r : Registers) := DefinedReplies.read (state r)
def supplied (r : Registers) (key : String) (xs : List Int) :=
  ∃ n, (state r).answer key xs = some n

theorem bank (r : Registers) (key : String) (xs : List Int)
    (h : ∃ v, answer fromSail r.fp key xs = some v) : supplied r key xs := by
  obtain ⟨v,h⟩ := h
  unfold supplied state environment respond
  dsimp only [sail]
  split
  · exact ⟨_,by rw [h]; rfl⟩
  · exact ⟨_,rfl⟩

theorem viaCarry (r : Registers) (key : String) (xs : List Int)
    (n : Nat) (h : ExecutionCarry.reply
      (ExecutionCarry.pair false ExecutionCarry.sail) r.carry key xs = (n : Int)) :
    supplied r key xs := by
  unfold supplied state environment respond
  dsimp only [sail]
  simp [h,show ¬(n:Int) < 0 by omega]

def small (w : Nat) : Expr → Bool
  | .num n => decide (n.toNat < 2^w)
  | .field f => f.width == w
  | .slice _ n _ _ => n == w
  | .join n a _ => decide (n ≤ w) && small (w-n) a
  | _ => false

theorem joined (l z : Int) (m w : Nat) (ok : l.toNat < 2^m) :
    (ExecutionWrites.append false w l z).toNat < 2^(m+w) := by
  simp only [ExecutionWrites.append,Bool.false_eq_true,↓reduceIte,Int.toNat_natCast,
    BitVec.toNat_append,BitVec.toNat_ofNat]
  apply Nat.or_lt_two_pow
  · rw [Nat.shiftLeft_eq,Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_right (Nat.lt_of_le_of_lt (Nat.mod_le _ _) ok)
      (Nat.two_pow_pos _)
  · exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
      (Nat.pow_le_pow_right (by decide) (by omega))

theorem bounded (r : Registers) (w : Nat) (e : Expr) (h : small w e = true) :
    (read r e).toNat < 2^w := by
  unfold read DefinedReplies.read
  induction e generalizing w with
  | num => exact of_decide_eq_true h
  | field f =>
    have eq : f.width = w := beq_iff_eq.mp h
    subst w
    exact (slice f r.word.toNat).isLt
  | slice lo n b a ih =>
    have eq : n = w := beq_iff_eq.mp h
    subst w
    simp only [eval,Bool.false_eq_true,↓reduceIte,Int.toNat_natCast]
    exact BitVec.isLt _
  | join n a z ia iz =>
    simp only [small,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [eval]
    have eq := joined _ (read r z) _ n (ia _ h.2)
    rw [Nat.sub_add_cancel h.1] at eq
    exact eq
  | _ => contradiction

theorem shift (r : Registers) (k : String) (x y : Int)
    (name : k = "first_shift_tuple" ∨ k = "second_shift_tuple")
    (a : x.toNat < 2^2) (b : y.toNat < 2^5) : supplied r k [x,y] := by
  apply bank
  have size : fromSail.shifts.length = 128 := lengths.1
  have h : 32*x.toNat+y.toNat < fromSail.shifts.length := by rw [size]; omega
  rcases name with rfl|rfl <;> simp [answer,List.getElem?_eq_getElem h]

theorem rounding (r : Registers) (x : Int) (a : x.toNat < 2^2) :
    supplied r "rounding" [x] := by
  apply bank
  have size : fromSail.rounding.length = 4 := lengths.2.1
  have h : x.toNat < fromSail.rounding.length := by rw [size]; exact a
  exact ⟨_,List.getElem?_eq_getElem h⟩

theorem mode (r : Registers) (x : Int) : supplied r "round_mode" [x] := by
  apply bank
  have size : fromSail.rounding.length = 4 := lengths.2.1
  have h : x.toNat / 2^22 % 4 < fromSail.rounding.length :=
    by rw [size]; exact Nat.mod_lt _ (by decide)
  exact ⟨_,List.getElem?_eq_getElem h⟩

theorem vfp (r : Registers) (x y : Int) (w : Nat)
    (size : widthIndex y = some w) (ok : w < 3) (a : x.toNat < 2^8) :
    supplied r "vfp_imm" [x,y] := by
  apply bank
  have n : fromSail.vfp.length = 768 := lengths.2.2.2.2
  have h : 256*w+x.toNat < fromSail.vfp.length := by rw [n]; omega
  simp [answer,size,List.getElem?_eq_getElem h]

theorem constant (r : Registers) (k : String) (i : Nat) (key : constantIndex k = some i)
    (lo : i < 3) (distinct : k ≠ "vfp_imm" ∧ k ≠ "first_shift_tuple" ∧ k ≠ "second_shift_tuple")
    (width : InnerBuiltin.requires r .sve) : supplied r k [0,read r e64] := by
  apply bank
  have size : fromSail.constants.length = 18 := lengths.2.2.1
  have existsWidth : ∃ w < 3, widthIndex (read r e64) = some w := by
    let v := BitVec.ofNat 2 (r.word.toNat / 2^22)
    have ok : v.toNat ≠ 0 := width
    have bits : read r e64 = (8:Int)*2^v.toNat := rfl
    rw [bits]
    have small := v.isLt
    have choices : v.toNat = 1 ∨ v.toNat = 2 ∨ v.toNat = 3 := by omega
    rcases choices with x|x|x
    · rw [x]; exact ⟨0,by decide,rfl⟩
    · rw [x]; exact ⟨1,by decide,rfl⟩
    · rw [x]; exact ⟨2,by decide,rfl⟩
  obtain ⟨w,hw,hit⟩ := existsWidth
  have h : 6*i+w < fromSail.constants.length := by rw [size]; omega
  simp [answer,distinct.1,distinct.2.1,distinct.2.2,key,hit,List.getElem?_eq_getElem h]

theorem mask (r : Registers) (kind : InnerMasks.Mode) (key : String)
    (which : key = "first_bitmasks" ∨ key = "second_bitmasks")
    (normal : InnerMasks.Normal kind r.word.toNat) :
    supplied r key (InnerMasks.args kind r.word.toNat) :=
  bank r key _ (InnerMasks.supplied _ _ _ _ normal key which)


inductive Mode where
  | direct | it | width | mask (kind : InnerMasks.Mode)
  deriving DecidableEq

def requirements (r : Registers) : Mode → Prop
  | .direct => True
  | .it => InnerBuiltin.requires r .it
  | .width => InnerBuiltin.requires r .sve
  | .mask kind => InnerMasks.Normal kind r.word.toNat

def request (r : Registers) : Expr → Prop
  | .oracle key n a b d e f =>
    supplied r key ([read r a,read r b,read r d,read r e,read r f].take n)
  | _ => False

def allows (ok : List Expr) : Expr → Bool
  | .num _ | .field _ => true
  | .slice _ _ _ a | .signed _ a => allows ok a
  | .join _ a b | .extend _ a b | .bin _ a b => allows ok a && allows ok b
  | .ite q a b => allows ok q && allows ok a && allows ok b
  | .oracle key n a b d e f => decide (Expr.oracle key n a b d e f ∈ ok) &&
    allows ok a && allows ok b && allows ok d && allows ok e && allows ok f

theorem defined (r : Registers) (ok : List Expr) (all : ∀ e ∈ ok, request r e)
    (x : Expr) (h : allows ok x = true) : DefinedReplies.defined (state r) x := by
  induction x with
  | num | field => trivial
  | slice _ _ _ _ ih | signed _ _ ih => exact ih h
  | join _ _ _ ia ib | extend _ _ _ ia ib | bin _ _ _ ia ib =>
    rw [allows,Bool.and_eq_true] at h
    exact ⟨ia h.1,ib h.2⟩
  | ite _ _ _ iq ia ib =>
    simp only [allows,Bool.and_eq_true] at h
    exact ⟨iq h.1.1,by split; exact ia h.1.2; exact ib h.2⟩
  | oracle k n a b d e f ia ib id' ie if' =>
    simp only [allows,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨member,x⟩,y⟩,u⟩,v⟩,w⟩ := h
    exact ⟨ia x,ib y,id' u,ie v,if' w,all _ member⟩

def checkedTrace (ok : List Expr) (g : Bool) (t : Trace) :=
  (!t.gated || g) && t.events.all (fun w => allows ok w.active && allows ok w.value) &&
    match t.kind with | .bits w => allows ok w | _ => true

theorem active (r : Registers) (ok : List Expr) (all : ∀ e ∈ ok, request r e)
    (g : Bool) (yes : (!g || EntryCondition.holds r.flags) = true)
    (t : Trace) (h : checkedTrace ok g t = true) :
    (!t.gated || EntryCondition.holds r.flags) = true ∧
      DefinedReplies.supported (state r) t := by
  simp only [checkedTrace,Bool.and_eq_true,List.all_eq_true] at h
  refine ⟨?_,?_,?_⟩
  · have flag := h.1.1
    cases g <;> cases x : t.gated <;> simp_all
  · intro w hw
    obtain ⟨a,b⟩ := h.1.2 w hw
    exact ⟨defined r ok all _ a,fun _ => defined r ok all _ b⟩
  · have cert := h.2
    cases e : t.kind <;> simp only [e] at cert ⊢ <;> first | trivial | exact defined r ok all _ cert

#print axioms defined
#print axioms active

#print axioms bank
#print axioms viaCarry
#print axioms joined
#print axioms bounded
#print axioms shift
#print axioms rounding
#print axioms mode
#print axioms vfp
#print axioms constant
#print axioms mask
end
end NiuePay.InnerReplies
