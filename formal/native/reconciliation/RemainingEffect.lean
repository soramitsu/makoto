import VectorEffectCompletion

/-! The remaining single-loop SVE register writes. The active stack
pointer is a separate input, since the X register with index 31 is zero. -/
namespace NiuePay.RemainingEffect
open InnerEffects
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
noncomputable section

abbrev Args := VectorEffect.Args

inductive Mode where
  | chooseLast | copyX | copyV | duplicateQ | duplicateX | moveP
  | divideR | divide | extend | recip | rsqrt | rotate
  deriving DecidableEq

structure Target where
  name : String
  arity : Nat
  source : Mode
  emitted : Mode
  paired : emitted = source

def get (a : Args) (n : Nat) := (VectorEffect.value a n).toNat

def valid (a : Args) (mode : Mode) : Prop :=
  get a 0 ∈ lengths ∧ get a 2 ∈ sizes ∧
  match mode with
  | .extend => 0 < get a 5 ∧ get a 5 ≤ get a 2
  | .rotate => 0 ≤ VectorEffect.value a 4
  | .duplicateQ => get a 3 < 128 / get a 2
  | .moveP => get a 3 < get a 2
  | .recip | .rsqrt => get a 2 = 32
  | _ => True

def rotate (w x n : Nat) : Nat :=
  let r := n % w
  (x >>> r) ||| ((x <<< (w-r)) % 2^w)

def divide (side : Bool) (w : Nat) (x y : Int) :=
  bits side w (if y = 0 then 0 else x.tdiv y)

theorem zero_divisor (side : Bool) (w : Nat) (x : Int) :
    divide side w x 0 = 0 := by
  cases side <;> simp [divide,bits]

/-- The non-increased-precision 9-bit reciprocal square-root estimate.
The largest candidate is 1023, since the factor is at least 257. -/
def search (factor : Nat) : Nat → Nat → Nat
  | 0, b => b
  | fuel+1,b =>
    if factor*(b+1)*(b+1) < 2^28 then search factor fuel (b+1) else b

theorem enough (factor fuel b : Nat) (lo : 257 ≤ factor) (budget : 1023 ≤ fuel+b) :
    2^28 ≤ factor * (search factor fuel b + 1) * (search factor fuel b + 1) := by
  induction fuel generalizing b with
  | zero =>
    have hb : 1024 ≤ b+1 := by omega
    rw [search]
    exact Nat.le_trans (by decide : 2^28 ≤ 257*1024*1024)
      (Nat.mul_le_mul (Nat.mul_le_mul lo hb) hb)
  | succ fuel ih =>
    rw [search]
    split
    · exact ih (b+1) (by omega)
    · omega

def estimate (root : Bool) (x : Nat) :=
  let a := x / 2^23
  if a < (if root then 128 else 256) then 2^32 - 1 else
    let b := if root then
        search (if a < 256 then 2*a+1 else ((a/2)*2+1)*2) 511 512
      else 2^19 / (a*2+1)
    (b+1)/2 * 2^23

/-- A predicate move sets a contiguous range of bits, starting at
offset imm·elements. All other bits use the chosen initial value. -/
def insert (baseIdx : Nat) (f old : Nat → Nat) : Nat → Nat → Nat
  | 0 => old
  | n+1 => fun i => if i = baseIdx+n then f n else insert baseIdx f old n i

theorem insert_eq (baseIdx : Nat) (f old : Nat → Nat) (n i : Nat) :
    insert baseIdx f old n i =
      if baseIdx ≤ i ∧ i < baseIdx+n then f (i-baseIdx) else old i := by
  induction n with
  | zero =>
    rw [insert,if_neg (by omega)]
  | succ n ih =>
    simp only [insert,ih]
    by_cases eq : i = baseIdx+n
    · rw [if_pos eq,if_pos (by omega)]
      congr 1
      omega
    · rw [if_neg eq]
      have h : (baseIdx ≤ i ∧ i < baseIdx + n) ↔ (baseIdx ≤ i ∧ i < baseIdx + (n+1)) := by omega
      simp only [h]

def moved (side : Bool) (s : State) (a : Args) : Nat → Nat :=
  let w := get a 2
  let n := get a 0 / w
  let start := n * get a 3
  let old := if get a 3 = 0 then 0 else s.z (get a 1)
  let src := fun i => low side (s.p (get a 4)) (i*(w/8)) 1
  let init := fun i => low side old i 1
  if side then insert start src init n
  else fun i => if start ≤ i ∧ i < start+n then src (i-start) else init i

theorem moved_eq (s : State) (a : Args) : moved true s a = moved false s a := by
  funext i
  simp only [moved,Bool.false_eq_true,↓reduceIte,insert_eq,low_eq]

def cell (side : Bool) (sp : Nat) (s : State) (a : Args) (mode : Mode) (i : Nat) : Nat :=
  let w := get a 2
  let n := get a 0 / w
  let read := fun k j => low side (s.z (get a k)) (j*w) w
  let x := read 1 i
  let y := read 4 i
  let pred := VectorEffect.predBit side (s.p (get a 3)) w
  let scalar := fun k => low side (if get a k = 31 then sp else s.x (get a k)) 0 w
  match mode with
  | .moveP => moved side s a i
  | .chooseLast =>
    match ((List.range n).filter pred).getLast? with
    | none => x
    | some j => read 5 (if get a 4 ≠ 0 then j else if j+1 ≥ n then 0 else j+1)
  | .duplicateQ =>
    let count := 128 / w
    packedLanes false w (fun _ => read 4 (i*count+get a 3)) count
  | .duplicateX => scalar 3
  | .rotate => rotate w (x ^^^ read 3 i) (get a 4)
  | _ => if pred i then
      let int := integer side (get a 5 != 0) w
      match mode with
      | .extend => bits side w (integer side (get a 6 != 0) (get a 5) y)
      | .copyX => scalar 4
      | .copyV => read 4 0
      | .divide => divide side w (int x) (int y)
      | .divideR => divide side w (int y) (int x)
      | .recip => estimate false y
      | .rsqrt => estimate true y
      | _ => x
    else x

theorem active (p w n i : Nat) (bounded : i < n / w)
    (on : VectorEffect.predBit false p w i = true) :
    VectorEffect.anyBit false p w n = true :=
  List.any_eq_true.mpr ⟨i,List.mem_range.mpr bounded,on⟩

theorem pred_eq : VectorEffect.predBit true = VectorEffect.predBit false := by
  funext p w i
  simp only [VectorEffect.predBit,low_eq]

theorem same_cell (sp : Nat) (s : State) (a : Args) (mode : Mode) :
    cell true sp s a mode = cell false sp s a mode := by
  funext i
  simp only [cell,divide,pred_eq,low_eq,integer_eq,bits_eq,moved_eq]

def width (a : Args) : Mode → Nat
  | .moveP => 1
  | .duplicateQ => 128
  | _ => get a 2

def effect (side : Bool) (mode : Mode) (a : Args) (sp : Nat) (s : State) (seed : Nat → Nat) :=
  let d := get a 1
  let w := width a mode
  let n := get a 0 / w
  let written := commit side (!side) (s.z d) n w (cell side sp s a mode) seed
  {s with z := update s.z d written}

theorem identical (mode : Mode) (a : Args) (sp : Nat) (s : State) (left right : Nat → Nat) :
    effect true mode a sp s right = effect false mode a sp s left := by
  simp only [effect,same_cell,Bool.not_true,Bool.not_false]
  rw [committed _ _ _ _ _ left]

variable {ε : Type}

def run (side : Bool) (t : Target) (a : Args) (sp : Nat) (seed : Nat → Nat) :
    Outcome ε → Outcome ε
  | .trapped why s => .trapped why s
  | .done s => .done (effect side (if side then t.emitted else t.source) a sp s seed)

def execute (side : Bool) (t : Target) (a : Args) (sp : Nat) (seed : Nat → Nat)
    (x : InnerEnable.Input) (entry : InnerEnable.Transfer ε) (s : State) :=
  (InnerEnable.before side x entry s).map (run side t a sp seed)

theorem enabled (t : Target) (a : Args) (sp : Nat) (left right : Nat → Nat)
    (x : InnerEnable.Input) (entry : InnerEnable.Transfer ε) (s : State)
    (feature : (x.sme || x.sve) = true) :
    ∃ after, execute true t a sp right x entry s = some after ∧
             execute false t a sp left x entry s = some after := by
  obtain ⟨before,h⟩ := InnerEnable.enabled x entry s feature
  refine ⟨run false t a sp left before,?_,?_⟩
  · rw [execute,h,Option.map_some]
    cases before with
    | trapped => rfl
    | done state =>
      simp only [run,Bool.false_eq_true,↓reduceIte,t.paired,identical _ _ sp state left right]
  · rw [execute,h,Option.map_some]

#print axioms zero_divisor
#print axioms enough
#print axioms insert_eq
#print axioms moved_eq
#print axioms active
#print axioms pred_eq
#print axioms same_cell
#print axioms identical
#print axioms enabled
end
end NiuePay.RemainingEffect
