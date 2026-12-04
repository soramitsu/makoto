import audit.NativeProof.CoreJsonMatch

namespace NativeProof.CoreGroups
open CoreJson CoreChunks

abbrev Part := String × J × String
abbrev Child := String × Bytes × String

inductive Children : List Child → List Part → Prop
  | nil : Children [] []
  | cons {k sep : String} (h : CoreChunks.parse b = some v) (t : Children xs ys) :
      Children ((k,b,sep)::xs) ((k,v,sep)::ys)

def array : List Part → Option (List J)
  | [] => some []
  | (k,v,sep)::rest => do
    guard (k=="" && sep==(if rest.isEmpty then "" else ","))
    return v :: (← array rest)

def object : List Part → Option (List (String × J))
  | [] => some []
  | (k,v,sep)::rest => do
    let name ← key k
    guard (sep==(if rest.isEmpty then "" else ","))
    let tail ← object rest
    guard (!tail.any (fun f => f.1==name))
    return (name,v)::tail

private theorem empty_eq (h : Children xs ys) : xs.isEmpty = ys.isEmpty := by cases h <;> rfl

theorem arrays (h : Children xs ys) : CoreChunks.array xs = array ys := by
  induction h with
  | nil => rfl
  | cons h tail ih => simp only [CoreChunks.array, array,empty_eq tail,h,ih]; rfl

theorem objects (h : Children xs ys) : CoreChunks.object xs = object ys := by
  induction h with
  | nil => rfl
  | cons h tail ih => simp only [CoreChunks.object, object,empty_eq tail,h,ih]; rfl

def group (first last : String) (ys : List Part) : Option J :=
  if first=="[" && last=="]" then (array ys).map J.arr
  else if first=="{" && last=="}" then (object ys).map J.obj
  else none

theorem result (first last : String) (h : Children xs ys) (valid : group first last ys = some v) :
    CoreChunks.parse (.group first last xs) = some v := by
  simpa only [CoreChunks.parse, arrays h, objects h, group] using valid

end NativeProof.CoreGroups
