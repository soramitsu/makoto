import EnableRows
import InnerCompletion

/-! Integer and bit-vector transfers after a common SVE access decision.
A temporary is indexed by output lanes. The emitted loop can read
its own current lane, but cannot read another lane of the temporary. -/
namespace NiuePay.VectorEffect
open InnerEffects
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
noncomputable section

abbrev Args := List Scalar.Arg

def value (a : Args) (n : Nat) : Int :=
  match a[n]? with
  | some (.number x) => x
  | some (.word _ x) => x
  | some (.boolVal b) => if b then 1 else 0
  | _ => 0

inductive Operator where
  | z | x | p | any | active
  | add | sub | mul | ediv | emod | min | max | neg | abs | shiftSat
  | shl | shr | and | or | xor | complement | ones | bits | integer | sat
  | less | ge | even | lnot | cond | pair
  | reverse | poly | pop | clz | cls | isZero
  deriving DecidableEq

inductive Expr where
  | lit (n : Nat)
  | param (index : Nat)
  | lane
  | previous
  | node (op : Operator) (a b c : Expr)

def mask (w x : Nat) := x % 2^w

def predBit (side : Bool) (p w i : Nat) :=
  low side p (i * (w/8)) 1 == 1

def anyBit (side : Bool) (p w size : Nat) :=
  (List.range (size / w)).any (predBit side p w)

def pair (side : Bool) (w hi lo : Nat) :=
  join side w (mask w hi) (mask w lo)

def satShift (side : Bool) (w : Nat) (x : Int) :=
  let edge : Int := w+1
  if side then (if x > edge then edge else if x < -edge then -edge else x)
  else min edge (max (-edge) x)

def reverseFields (w unit x : Nat) :=
  let count := w / unit
  packedLanes false unit (fun i => low false x ((count-1-i)*unit) unit) count

def polynomial (w a b : Nat) :=
  (List.range w).foldl (fun p i => if b.testBit i then p ^^^ (a <<< i) else p) 0

def truth (b : Bool) : Int := if b then 1 else 0

def compute (side : Bool) (s : State) (u v k : Int) : Operator → Int
  | .z => low side (s.z u.toNat) (v.toNat * k.toNat) k.toNat
  | .x => if u = 31 then 0 else low side (s.x u.toNat) 0 v.toNat
  | .p => low side (s.p u.toNat) 0 v.toNat
  | .any => truth (anyBit side u.toNat v.toNat k.toNat)
  | .active => truth (predBit side u.toNat v.toNat k.toNat)
  | .add => u+v
  | .sub => u-v
  | .mul => u*v
  | .ediv => u/v
  | .emod => u%v
  | .min => min u v
  | .max => max u v
  | .neg => -u
  | .abs => u.natAbs
  | .shiftSat => satShift side v.toNat u
  | .shl => u * 2^v.toNat
  | .shr => u / 2^v.toNat
  | .and => u.toNat &&& v.toNat
  | .or => u.toNat ||| v.toNat
  | .xor => u.toNat ^^^ v.toNat
  | .complement => u.toNat ^^^ (2^v.toNat-1 : Nat)
  | .ones => (2^u.toNat-1 : Nat)
  | .bits => bits side v.toNat u
  | .integer => integer side (k != 0) v.toNat u.toNat
  | .sat => bits side v.toNat (clamp side (k != 0) v.toNat u)
  | .less => truth (decide (u < v))
  | .ge => truth (decide (u ≥ v))
  | .even => truth (u % 2 == 0)
  | .lnot => truth (u == 0)
  | .cond => if u = 0 then k else v
  | .pair => pair side k.toNat u.toNat v.toNat
  | .reverse => reverseFields v.toNat k.toNat u.toNat
  | .poly => polynomial k.toNat u.toNat v.toNat
  | .pop => (List.range v.toNat).countP u.toNat.testBit
  | .clz => v.toNat - u.toNat.log2.succ * (if u = 0 then 0 else 1)
  | .cls =>
    let t := mask (v.toNat-1) ((u.toNat >>> 1) ^^^ u.toNat)
    ((v.toNat-1) - t.log2.succ * (if t = 0 then 0 else 1) : Nat)
  | .isZero => truth (u == 0)

theorem satShift_eq (w : Nat) (x : Int) :
    satShift true w x = satShift false w x := by
  simp only [satShift,Bool.false_eq_true,↓reduceIte]
  repeat' first | split | omega

theorem compute_eq (s : State) (u v k : Int) (op : Operator) :
    compute true s u v k op = compute false s u v k op := by
  have p : predBit true = predBit false := by
    funext x w i
    simp only [predBit,low_eq]
  have j (w hi lo : Nat) : pair true w hi lo = pair false w hi lo :=
    join_eq _ _ _ (Nat.mod_lt _ (Nat.two_pow_pos _))
  cases op <;> simp only [compute,anyBit,p,low_eq,integer_eq,clamp_eq,bits_eq,j,satShift_eq]

def eval (side : Bool) (s : State) (a : Args) (i old : Nat) : Expr → Int
  | .lit n => n
  | .param n => value a n
  | .lane => i
  | .previous => old
  | .node op x y z => compute side s
      (eval side s a i old x) (eval side s a i old y) (eval side s a i old z) op

def independent : Expr → Bool
  | .previous => false
  | .node _ x y z => independent x && independent y && independent z
  | _ => true

theorem eval_eq (s : State) (a : Args) (i x y : Nat) (e : Expr)
    (ready : x = y ∨ independent e = true) :
    eval true s a i x e = eval false s a i y e := by
  induction e with
  | previous =>
    simp only [independent,Bool.false_eq_true,or_false] at ready
    cases ready
    rfl
  | node op l m n li mi ni =>
    simp only [independent,Bool.and_eq_true] at ready
    rw [eval,eval,li (ready.imp_right (·.1.1)),mi (ready.imp_right (·.1.2)),
      ni (ready.imp_right (·.2)),compute_eq]
  | _ => rfl

/-- Number of iterations is VL divided by the full output width.
Narrow stores within an output pair have already been grouped. -/
structure Plan where
  dest : Nat
  size : Nat
  doubled : Bool
  initialized : Bool
  expr : Expr

def Plan.width (p : Plan) (a : Args) :=
  (if p.doubled then 2 else 1) * (value a p.size).toNat

def Plan.clean (p : Plan) := p.initialized || independent p.expr

def initial (p : Plan) (a : Args) (s : State) (seed : Nat → Nat) (side : Bool) (i : Nat) :=
  let w := p.width a
  if p.initialized then low side (s.z (value a p.dest).toNat) (i*w) w else seed i

def cell (p : Plan) (a : Args) (s : State) (side : Bool) (i old : Nat) :=
  bits side (p.width a) (eval side s a i old p.expr)

def loop (step : Nat → Nat → Nat) (seed : Nat → Nat) : Nat → Nat → Nat
  | 0 => seed
  | n+1 => let r := loop step seed n
           update r n (step n (r n))

theorem loop_at (step : Nat → Nat → Nat) (seed : Nat → Nat) (n i : Nat) :
    loop step seed n i = if i < n then step i (seed i) else seed i := by
  induction n with
  | zero => simp [loop]
  | succ n ih =>
    have prior := ih
    by_cases hit : i = n
    · subst i
      simp [loop,update,prior]
    · have lt : i < n+1 ↔ i < n := by omega
      simp only [loop,update,hit,↓reduceIte,ih,lt]


def lanes (side : Bool) (p : Plan) (a : Args) (s : State) (seed : Nat → Nat) :=
  let init := initial p a s seed side
  let n := (value a 0).toNat / p.width a
  if side then loop (cell p a s true) init n
  else fun i => cell p a s false i (init i)

theorem same_lanes (p : Plan) (ok : p.clean = true) (a : Args) (s : State)
    (left right : Nat → Nat) (i : Nat) (inside : i < (value a 0).toNat / p.width a) :
    lanes true p a s right i = lanes false p a s left i := by
  simp only [lanes,Bool.false_eq_true,↓reduceIte,loop_at,inside,cell,bits_eq]
  apply congrArg
  apply eval_eq
  cases h : p.initialized with
  | false => exact Or.inr (by simpa only [Plan.clean,h,Bool.false_or] using ok)
  | true => exact Or.inl (by simp [initial,h,low_eq])

def output (side : Bool) (p : Plan) (a : Args) (s : State) (seed : Nat → Nat) :=
  let w := p.width a
  let n := (value a 0).toNat / w
  let fresh := packedLanes side w (lanes side p a s seed) n
  let old := s.z (value a p.dest).toNat
  let high := if side then old >>> (n*w) else old / 2^(n*w)
  join side (n*w) high fresh

theorem output_eq (p : Plan) (ok : p.clean = true) (a : Args) (s : State)
    (left right : Nat → Nat) :
    output true p a s right = output false p a s left := by
  simp only [output,Bool.false_eq_true,↓reduceIte,Nat.shiftRight_eq_div_pow]
  rw [pack_eq _ _ _ _ (same_lanes p ok a s left right),join_eq _ _ _ (fits _ _ _)]

def effect (side : Bool) (p : Plan) (a : Args) (s : State) (seed : Nat → Nat) :=
  {s with z := update s.z (value a p.dest).toNat (output side p a s seed)}

theorem identical (p : Plan) (ok : p.clean = true) (a : Args) (s : State)
    (left right : Nat → Nat) :
    effect true p a s right = effect false p a s left := by
  simp only [effect,output_eq p ok a s left right]

theorem untouched (side : Bool) (p : Plan) (a : Args) (s : State) (seed : Nat → Nat)
    (i : Nat) (other : i ≠ (value a p.dest).toNat) : (effect side p a s seed).z i = s.z i := by
  simp only [effect,update,other,↓reduceIte]

theorem upper (p : Plan) (ok : p.clean = true) (a : Args) (s : State) (seed : Nat → Nat)
    (exactWidth : (value a 0).toNat / p.width a * p.width a = (value a 0).toNat) :
    output true p a s seed / 2^(value a 0).toNat =
      s.z (value a p.dest).toNat / 2^(value a 0).toNat := by
  rw [output_eq p ok a s seed seed]
  simp only [output,join,Bool.false_eq_true,↓reduceIte,exactWidth]
  have bound := fits (p.width a) (lanes false p a s seed) ((value a 0).toNat / p.width a)
  rw [exactWidth] at bound
  rw [Nat.add_comm,Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
      Nat.div_eq_of_lt bound,Nat.zero_add]

/-- Source and emitted terms are reconstructed separately. -/
structure Target where
  name : String
  arity : Nat
  source : Plan
  emitted : Plan
  paired : emitted = source
  ready : source.clean = true

variable {ε : Type}

def run (side : Bool) (t : Target) (a : Args) (seed : Nat → Nat) :
    Outcome ε → Outcome ε
  | .trapped why s => .trapped why s
  | .done s => .done (effect side (if side then t.emitted else t.source) a s seed)

theorem after_check (t : Target) (a : Args) (left right : Nat → Nat) (before : Outcome ε) :
    run true t a right before = run false t a left before := by
  cases before with
  | trapped => rfl
  | done s =>
    simp only [run,Bool.false_eq_true,↓reduceIte,t.paired,identical t.source t.ready a s left right]

def execute (side : Bool) (t : Target) (a : Args) (seed : Nat → Nat)
    (x : InnerEnable.Input) (entry : InnerEnable.Transfer ε) (s : State) :=
  (InnerEnable.before side x entry s).map (run side t a seed)

theorem enabled (t : Target) (a : Args) (left right : Nat → Nat)
    (x : InnerEnable.Input) (entry : InnerEnable.Transfer ε) (s : State)
    (feature : (x.sme || x.sve) = true) :
    ∃ after, execute true t a right x entry s = some after ∧
             execute false t a left x entry s = some after := by
  obtain ⟨before,h⟩ := InnerEnable.enabled x entry s feature
  refine ⟨run false t a left before,?_,?_⟩
  · rw [execute,h,Option.map_some,after_check t a left]
  · rw [execute,h,Option.map_some]

#print axioms satShift_eq
#print axioms compute_eq
#print axioms eval_eq
#print axioms loop_at
#print axioms same_lanes
#print axioms output_eq
#print axioms identical
#print axioms untouched
#print axioms upper
#print axioms after_check
#print axioms enabled
end
end NiuePay.VectorEffect
