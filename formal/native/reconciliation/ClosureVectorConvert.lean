import ClosureVectorEffects

/-! Separate FPToFixed element operations, composed with the packed decoder. -/
namespace NiuePay.ClosureVectorConvert
open NiuePay.ClosureVectorNumber NiuePay.ClosureVectorUnpack NiuePay.ClosureVectorEffects
open NiuePay.ConcreteVector NiuePay.ConcreteVectorBits NiuePay.ConcreteVectorDecode
open NiuePay.IntegratedFloatRounding
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 128

variable {σ : Type} {w : Nat}

structure Plan (w : Nat) where
  output : BitVec w
  events : List Event

def sailEarly (x : Datum) : List Event :=
  (if x.denormFlag then [.denorm] else []) ++
  (if x.kind = .sNaN ∨ x.kind = .qNaN then [.invalid] else [])

def cEarly (x : Datum) : List Event :=
  let nan := if x.kind == .sNaN then true else x.kind == .qNaN
  let next := if nan then [Event.invalid] else []
  if x.denormFlag then .denorm :: next else next

theorem early (x : Datum) : cEarly x = sailEarly x := by
  cases x with
  | mk kind value flag => cases kind <;> cases flag <;> rfl

def finalEvent (overflow inexact : Bool) : List Event :=
  if overflow then [.invalid] else if inexact then [.inexact] else []

theorem overflowPriority (ix : Bool) : finalEvent true ix = [.invalid] := rfl

def sourceResult (m : Direction) (unsigned negative : Bool) (d : Datum) (w : Nat) : Plan w :=
  let n := signed negative d.value.num
  let (integer,ix) := source m n d.value.den
  let (result,overflow) := specSat w unsigned integer
  ⟨result, sailEarly d ++ finalEvent overflow ix⟩

def cResult (m : Direction) (unsigned negative : Bool) (d : Datum) (w : Nat) : Plan w :=
  let scaled := product d.value (two 0)
  let (integer,ix) := generated m (signed negative scaled.num) scaled.den
  let (result,overflow) := emittedSat w unsigned integer
  let late := if overflow then [Event.invalid] else if ix then [Event.inexact] else []
  ⟨result, cEarly d ++ late⟩

def oracleResult (m : Direction) (unsigned negative : Bool) (d : Datum) (w : Nat) : Plan w :=
  let n : Int := d.value.num
  let den : Int := d.value.den
  let integer := fromMagnitude m negative (n/den) (n%den) den
  let (result,overflow) := specSat w unsigned integer
  ⟨result, sailEarly d ++ finalEvent overflow (n%den != 0)⟩

theorem noScale (v : Magnitude) : product v (two 0) = v := by
  simp [inversion,product]

theorem results (m : Direction) (u neg : Bool) (d : Datum) (w : Nat) :
    cResult m u neg d w = sourceResult m u neg d w := by
  simp only [cResult,sourceResult,noScale,floor,sat,early,finalEvent]

theorem oracle (m : Direction) (u neg : Bool) (d : Datum) (w : Nat) :
    cResult m u neg d w = oracleResult m u neg d w := by
  simp only [cResult,oracleResult,noScale,magnitude,sat,early,finalEvent]

def sailPlan (cfg : Settings) (mode : Direction) (u : Bool) (k : Nat) (x : BitVec w) : Plan w :=
  let raw := fields sailSlice (format w) x.toNat
  let datum := ClosureVectorUnpack.sail (format w) raw (control cfg.fpcr cfg.alt) k
  sourceResult mode u raw.negative datum w

def cPlan (cfg : Settings) (mode : Direction) (u : Bool) (k : Nat) (x : BitVec w) : Plan w :=
  let raw := fields cSlice (format w) x.toNat
  let datum := ClosureVectorUnpack.emitted (format w) raw (control cfg.fpcr cfg.alt) k
  cResult mode u raw.negative datum w

theorem plans (cfg : Settings) (m : Direction) (u : Bool) (k : Nat) (x : BitVec w) :
    cPlan cfg m u k x = sailPlan cfg m u k x := by
  simp only [cPlan,sailPlan,extracted,unpack,results]

def perform (step : Step σ) (p : Plan w) (s : State σ) : State σ × Option (BitVec w) :=
  let (s',exception) := run step p.events s
  (s', if exception then none else some p.output)

def cOp (cfg : Settings) (take : Deliver σ) (m : Direction) (u : Bool) :
    Convert w (State σ) :=
  fun x => perform (cStep cfg take) (cPlan cfg m u 1000000 x)

def sailOp (cfg : Settings) (choice : Choices) (take : Deliver σ) (m : Direction) (u : Bool) :
    Convert w (State σ) :=
  fun x => perform (sourceStep cfg choice take) (sailPlan cfg m u 1000000 x)

theorem operations (cfg : Settings) (choice : Choices) (ok : choice = selected ∨ noTrap cfg)
    (take : Deliver σ) (m : Direction) (u : Bool) :
    cOp cfg take m u = (sailOp cfg choice take m u : Convert w (State σ)) := by
  have eq : cStep cfg take = sourceStep cfg choice take := by
    rcases ok with rfl | h
    · exact process cfg take
    · exact disabled cfg h choice take
  funext x
  simp only [cOp,sailOp,plans,eq]

theorem status (cfg : Settings) (ok : noTrap cfg) (take : Deliver σ) (m : Direction) (u : Bool)
    (x : BitVec w) (s : State σ) :
    let p := sailPlan cfg m u 1000000 x
    cOp cfg take m u x s = ({s with fpsr := s.fpsr ||| flags p.events}, some p.output) := by
  simp [cOp,perform,accumulates cfg ok,plans]

def dir : Option Nat → Direction
  | some 1 => .positive
  | some 2 => .negative
  | some 3 => .zero
  | some 4 => .nearestAway
  | _ => .nearestEven

def encode : Direction → Nat
  | .nearestEven => 0
  | .positive => 1
  | .negative => 2
  | .zero => 3
  | .nearestAway => 4

theorem direction (kind : Kind) (ok : kind ≠ .fromInt) (x y : Bool) :
    some (encode (dir (sailMode kind x y))) = sailMode kind x y := by
  cases kind <;> cases x <;> cases y <;> first | contradiction | decide

/-- On an accepted decoder entry the two element operations are constructed
    separately. Only trap delivery and the architectural inputs are shared. -/
theorem throughConversion (shape : Shape) (kind : shape.kind ≠ .fromInt) (f : Fields)
    (rd rn : RegNo) (a : Args) (h : ConcreteVectorDecode.emitted shape f rd rn = some a)
    (cfg : Settings) (choice : Choices) (ok : choice = selected ∨ noTrap cfg)
    (take : Deliver σ) (file : Nat → BitVec 128) (s : State σ) (merge : Bool) :
    let src := file a.source
    let prior := file a.dest
    let width := a.size.width
    let n := a.size.elements
    let m := dir a.rounding
    let c := (cOp cfg take m a.unsigned : Convert a.size.width (State σ))
    let spec := (sailOp cfg choice take m a.unsigned : Convert a.size.width (State σ))
    ConcreteVectorDecode.sail shape f rd rn = some a ∧
    some (encode m) = a.rounding ∧
    (packed c (src.setWidth a.size.data) ((n:Int)-1) (n+1) 0 (initial n merge prior) s).map
      (view width) =
    some (foreachLane spec (lane width src) (List.range' 0 n) (start n merge (lane width prior)) s) := by
  dsimp only
  have both := throughLoop shape f rd rn a h
    (sailOp cfg choice take (dir a.rounding) a.unsigned) file s merge
  refine ⟨both.1,?_,?_⟩
  · rw [decode,ConcreteVectorDecode.sail,Option.map_eq_some_iff] at h
    obtain ⟨_,_,rfl⟩ := h
    exact direction shape.kind kind f.o1 f.o2
  · rw [operations cfg choice ok]
    exact both.2

#print axioms early
#print axioms overflowPriority
#print axioms noScale
#print axioms results
#print axioms oracle
#print axioms plans
#print axioms operations
#print axioms status
#print axioms direction
#print axioms throughConversion
end NiuePay.ClosureVectorConvert
