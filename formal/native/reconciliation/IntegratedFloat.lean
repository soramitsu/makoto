/- A64 scalar FP conversion. A row fixes only the high 22 instruction bits.
   Its eight entries cover both JSCVT settings and four FPCR rounding modes. -/
namespace NiuePay.IntegratedFloat
set_option autoImplicit false

structure Row where
  base : Nat
  lines : List Nat
  observed : List (List Nat)

def fault (r : Row) (i : Nat) : List Nat :=
  let line := r.lines[i]?.getD 0
  [0,line%256,line/256,0,0,0,0]

def source (r : Row) (setting : Nat) : List Nat :=
  let word := r.base
  let opcode := word / 65536 % 8
  let mode := word / 524288 % 4
  let ftype := word / 4194304 % 4
  let w := if word / 2147483648 == 1 then 64 else 32
  let f := match ftype with
    | 0 => 32
    | 1 => 64
    | 2 => 128
    | _ => 16
  let key := (opcode/2)*4+mode
  let u := opcode%2
  if ftype == 2 && key != 13 then fault r 0
  else match key with
    | 0 | 1 | 2 | 3 => [1,f,w,0,0,mode,u]
    | 4 => [1,f,w,1,0,setting%4,u]
    | 8 => [1,f,w,0,0,4,u]
    | 12 => if f != 16 && f != w then fault r 2 else [1,f,w,2+u,0,0,0]
    | 13 => if w != 64 || f != 128 then fault r 3 else [1,64,w,2+u,1,0,0]
    | 15 => if setting < 4 then fault r 4 else [1,f,w,4,0,3,u]
    | _ => fault r 5

def size (f : Nat) : Bool := f == 16 || f == 32 || f == 64

/-- Preconditions at the actual execution assertions. Merging changes only
    the container of integer-to-float conversion, not the conversion width. -/
def assertions (merge : Bool) : List Nat → Bool
  | [0,_,_,0,0,0,0] => true
  | [1,f,w,op,part,_,_] =>
    let fs := if op == 1 && merge then 128 else f
    size f && (w == 32 || w == 64) && (part == 0 || (part == 1 && fs == 64)) &&
      match op with
      | 0 => size fs && size w
      | 1 => size f && size w && decide (f ≤ fs)
      | 2 => decide (fs ≤ w)
      | 3 => decide (0 < fs ∧ fs-1 < w)
      | 4 => fs == 64 && w == 32
      | _ => false
  | _ => false

def checked (r : Row) : Bool :=
  r.base % 1024 == 0 && decide (r.base < 2^32) && r.observed.length == 8 &&
  (List.range 8).all fun i =>
    let v := source r i
    r.observed[i]? == some v && assertions false v && assertions true v

theorem fields (r : Row) (h : checked r = true) (d n : Fin 32) :
    let word := r.base + 32*n.val + d.val
    word < 2^32 ∧ word % 32 = d.val ∧ word / 32 % 32 = n.val ∧
    word / 1024 = r.base / 1024 := by
  simp only [checked,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  have a := h.1.1.1
  have b := h.1.1.2
  dsimp
  omega

theorem registers (r : Row) (h : checked r = true) (d n : Fin 32) (i : Nat) :
    source {r with base := r.base + 32*n.val + d.val} i = source r i := by
  have low := (fields r h d n).2.2.2
  let word := r.base + 32*n.val + d.val
  have op : word / 65536 = r.base / 65536 := by unfold word; omega
  have mode : word / 524288 = r.base / 524288 := by unfold word; omega
  have ft : word / 4194304 = r.base / 4194304 := by unfold word; omega
  have sf : word / 2147483648 = r.base / 2147483648 := by unfold word; omega
  change source {r with base := word} i = _
  simp only [source,op,mode,ft,sf,fault]

theorem calls (r : Row) (h : checked r = true) (js : Bool) (rounding : Fin 4) (merge : Bool) :
    let i := (if js then 4 else 0) + rounding.val
    r.observed[i]? = some (source r i) ∧ assertions merge (source r i) = true := by
  let i := (if js then 4 else 0) + rounding.val
  have mem : i ∈ List.range 8 := List.mem_range.mpr (by unfold i; split <;> omega)
  have ok := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 i mem
  simp only [Bool.and_eq_true,beq_iff_eq] at ok
  exact ⟨ok.1.1,by cases merge; exact ok.1.2; exact ok.2⟩

#print axioms fields
#print axioms registers
#print axioms calls
end NiuePay.IntegratedFloat
