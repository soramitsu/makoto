import VectorEffectCompletion

/-! Predicate writes, masked integer comparisons and the NZCV updates
that inspect the low predicate bit of each element. -/
namespace NiuePay.PredicateEffect
open InnerEffects
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
noncomputable section

abbrev Args := VectorEffect.Args

inductive Mode where
  | pAnd | pBic | pEor | pNand | pNor | pOrn | pOrr | pSel
  | immediate | vector | wide | pFalse | pRev
  deriving DecidableEq

structure Target where
  name : String
  arity : Nat
  source : Mode
  emitted : Mode
  paired : emitted = source

def get (a : Args) (n : Nat) := (VectorEffect.value a n).toNat

def test (a : Args) (n : Nat) := get a n != 0

def relation (a : Args) (x y : Int) : Bool :=
  match (a[6]? : Option Scalar.Arg) with
  | some (.tag "SVECmp" 0) => x == y
  | some (.tag "SVECmp" 1) => x != y
  | some (.tag "SVECmp" 2) => decide (x ≥ y)
  | some (.tag "SVECmp" 3) => decide (x > y)
  | some (.tag "SVECmp" 4) => decide (x < y)
  | some (.tag "SVECmp" 5) => decide (x ≤ y)
  | _ => false

def logic (x y : Bool) : Mode → Bool
  | .pAnd => x && y
  | .pBic => x && !y
  | .pEor => x != y
  | .pNand => !(x && y)
  | .pNor => !(x || y)
  | .pOrn => x || !y
  | .pOrr => x || y
  | .pSel => x
  | _ => false

def laneWidth (a : Args) (mode : Mode) :=
  if mode = .pFalse then 8 else get a 2

def cell (side : Bool) (s : State) (a : Args) (mode : Mode) (i : Nat) : Nat :=
  let vl := get a 0
  let w := laneWidth a mode
  let ps := w/8
  let group := s.p (get a 3)
  let pred := fun j => VectorEffect.predBit side (s.p (get a j)) w i
  let read := fun j off width =>
    let z := if VectorEffect.anyBit side group w vl then s.z (get a j) else 0
    integer side (test a 7) width (low side z (off*width) width)
  let cmp := fun y => relation a (read 5 i w) y
  match mode with
  | .pFalse => 0
  | .pRev => low side group ((vl/w-1-i)*ps) ps
  | _ => Bool.toNat (if pred 3 then
      match mode with
      | .immediate => cmp (VectorEffect.value a 4)
      | .vector => cmp (read 4 i w)
      | .wide => cmp (read 4 (i*w/64) 64)
      | _ => logic (pred 5) (pred 4) mode
    else mode == .pSel && pred 4)

/-- Each eligible predicate element contributes one bit. The scans
for first active, none active and last active are on the governing
predicate. Each element contributes its low predicate bit. -/
def scan (side : Bool) (mask result w n : Nat) : Bool × Bool × Bool × Bool :=
  let whereActive := (List.range n).filter (VectorEffect.predBit side mask w)
  let sample := VectorEffect.predBit side result w
  let first := (whereActive.head?.map sample).getD false
  let last := (whereActive.getLast?.map sample).getD false
  (first,!whereActive.any sample,!last,false)

def changeFlags (mode : Mode) (a : Args) :=
  match mode with
  | .pFalse | .pRev | .pSel => false
  | .immediate | .wide | .vector => true
  | _ => test a 6

def effect (side : Bool) (mode : Mode) (a : Args) (s : State) (seed : Nat → Nat) :=
  let d := get a 1
  let w := laneWidth a mode
  let n := get a 0 / w
  let written := commit side (!side) (s.p d) n (w/8) (cell side s a mode) seed
  let flags := if changeFlags mode a then scan side (s.p (get a 3)) written w n else s.nzcv
  {s with p := update s.p d written, nzcv := flags}

theorem pred_eq : VectorEffect.predBit true = VectorEffect.predBit false := by
  funext x w i
  simp only [VectorEffect.predBit,low_eq]

theorem same_cell (s : State) (a : Args) (mode : Mode) :
    cell true s a mode = cell false s a mode := by
  funext i
  cases mode <;> simp only [cell,VectorEffect.anyBit,pred_eq,low_eq,integer_eq]
  all_goals rfl

theorem flags_eq (mask result w n : Nat) :
    scan true mask result w n = scan false mask result w n := by
  simp only [scan,pred_eq]

theorem mask_empty (result w n : Nat) :
    scan false 0 result w n = (false,true,true,false) := by
  have missing (i : Nat) : VectorEffect.predBit false 0 w i = false := by
    simp [VectorEffect.predBit,low]
  have empty : (List.range n).filter (VectorEffect.predBit false 0 w) = [] := by
    apply List.filter_eq_nil_iff.mpr
    exact fun i _ => by simp [missing i]
  simp [scan,empty]

theorem identical (mode : Mode) (a : Args) (s : State) (left right : Nat → Nat) :
    effect true mode a s right = effect false mode a s left := by
  simp only [effect,same_cell,flags_eq,Bool.not_true,Bool.not_false]
  rw [committed _ _ _ _ _ left]

theorem untouched (side : Bool) (mode : Mode) (a : Args) (s : State) (seed : Nat → Nat)
    (i : Nat) (other : i ≠ get a 1) : (effect side mode a s seed).p i = s.p i := by
  simp only [effect,update,other,↓reduceIte]

variable {ε : Type}

def run (side : Bool) (t : Target) (a : Args) (seed : Nat → Nat) :
    Outcome ε → Outcome ε
  | .trapped why s => .trapped why s
  | .done s => .done (effect side (if side then t.emitted else t.source) a s seed)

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
  · rw [execute,h,Option.map_some]
    cases before with
    | trapped => rfl
    | done state =>
      simp only [run,Bool.false_eq_true,↓reduceIte,t.paired,identical _ _ state left right]
  · rw [execute,h,Option.map_some]

#print axioms pred_eq
#print axioms same_cell
#print axioms flags_eq
#print axioms mask_empty
#print axioms identical
#print axioms untouched
#print axioms enabled
end
end NiuePay.PredicateEffect
