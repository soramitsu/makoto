import ExecutionReplies

namespace NiuePay.InnerMasks
open ExecutionWrites ExecutionReplies
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

inductive Mode where
  | sliced | logical | bitfield
  deriving DecidableEq

def packed : Expr := .field ⟨5,13,by decide,by decide⟩

def dataSize : Expr :=
  .ite (.bin .eq (.bin .eq (.field ⟨31,1,by decide,by decide⟩) (.num 1)) (.num 0))
    (.num 32) (.num 64)

def direct (immediate : Int) : List Expr :=
  [.field ⟨22,1,by decide,by decide⟩,.field ⟨10,6,by decide,by decide⟩,
    .field ⟨16,6,by decide,by decide⟩,.num immediate,dataSize]

def terms : Mode → List Expr
  | .sliced => [.slice 12 1 (by decide) packed,.slice 0 6 (by decide) packed,
      .slice 6 6 (by decide) packed,.num 1,.num 64]
  | .logical => direct 1
  | .bitfield => direct 0

def args (kind : Mode) (word : Nat) : List Int :=
  (terms kind).map (eval ⟨word,false,fun _ _ => 0⟩ false)

theorem fields (f : Frame) (c : Bool) (kind : Mode) :
    (terms kind).map (eval f c) = args kind f.word := by
  have same : eval f c = eval f false := by
    cases c
    · rfl
    · exact funext (expression f)
  rw [same]
  cases kind <;> rfl

def result : List Int → Masks
  | [n,s,r,i,m] => masks n.toNat s.toNat r.toNat (test i) m.toNat
  | _ => .assertion

def Normal (kind : Mode) (word : Nat) := ∃ x y, result (args kind word) = .pair x y

theorem pair (b : Bank) (fp : BitVec 64) (xs : List Int) (x y : Nat)
    (ok : result xs = .pair x y) :
    answer b fp "first_bitmasks" xs = some x ∧ answer b fp "second_bitmasks" xs = some y := by
  unfold result at ok
  split at ok
  · simp [answer,ok]
  · contradiction

theorem supplied (b : Bank) (fp : BitVec 64) (kind : Mode) (word : Nat)
    (normal : Normal kind word) (key : String)
    (which : key = "first_bitmasks" ∨ key = "second_bitmasks") :
    ∃ v, answer b fp key (args kind word) = some v := by
  obtain ⟨x,y,r⟩ := normal
  have good := pair b fp _ x y r
  rcases which with rfl | rfl
  · exact ⟨x,good.1⟩
  · exact ⟨y,good.2⟩

#print axioms fields
#print axioms pair
#print axioms supplied
end NiuePay.InnerMasks
