import audit.NativeProof.CoreChunks

namespace NativeProof.CoreJsonMatch
open CoreJson

private def equal [DecidableEq α] (x y : α) : Option (PLift (x=y)) :=
  if h : x=y then some ⟨h⟩ else none

mutual
  def value (a b : J) : Option (PLift (a=b)) :=
    match a,b with
    | .nil,.nil => some ⟨rfl⟩
    | .nat x,.nat y => do let ⟨h⟩ ← equal x y; return ⟨congrArg J.nat h⟩
    | .str x,.str y => do let ⟨h⟩ ← equal x y; return ⟨congrArg J.str h⟩
    | .bool x,.bool y => do let ⟨h⟩ ← equal x y; return ⟨congrArg J.bool h⟩
    | .arr xs,.arr ys => do let ⟨h⟩ ← list xs ys; return ⟨congrArg J.arr h⟩
    | .obj xs,.obj ys => do let ⟨h⟩ ← object xs ys; return ⟨congrArg J.obj h⟩
    | _,_ => none
  termination_by structural a

  def list (xs ys : List J) : Option (PLift (xs=ys)) :=
    match xs,ys with
    | [],[] => some ⟨rfl⟩
    | x::xs',y::ys' => do
      let ⟨h⟩ ← value x y
      let ⟨r⟩ ← list xs' ys'
      return ⟨by cases h; cases r; rfl⟩
    | _,_ => none
  termination_by structural xs

  def object (xs ys : List (String × J)) : Option (PLift (xs=ys)) :=
    match xs,ys with
    | [],[] => some ⟨rfl⟩
    | (k,x)::xs',(l,y)::ys' => do
      let ⟨key⟩ ← equal k l
      let ⟨h⟩ ← value x y
      let ⟨r⟩ ← object xs' ys'
      return ⟨by cases key; cases h; cases r; rfl⟩
    | _,_ => none
  termination_by structural xs
end

def agrees (result : Option J) (expected : J) : Bool :=
  (result >>= (fun v => (value v expected).map (fun _ => ()))).isSome

theorem sound (result : Option J) (expected : J) (ok : agrees result expected = true) :
    result = some expected := by
  cases result with
  | none => simp [agrees] at ok
  | some v =>
    cases h : value v expected with
    | none => simp [agrees,h] at ok
    | some witness => exact congrArg some witness.down

end NativeProof.CoreJsonMatch
