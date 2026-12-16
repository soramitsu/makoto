import audit.NativeProof.CanonicalCertificate

namespace NativeProof.SerdeValueWriter
open EvidenceWire

/-- The three representations used by serde_json::Number without arbitrary_precision. -/
inductive Number where
  | nonnegative (n : Nat)
  | negative (z : Int)
  | float

def decimal : Number → Option String
  | .nonnegative n => if n < 2^63 then some (toString n) else none
  | .negative z => if -(2^63 : Int) ≤ z ∧ z < 0 then some (toString z) else none
  | .float => none

inductive Value where
  | null | bool (v : Bool) | number (v : Number) | string (v : String)
  | array (xs : List Value) | object (members : List (String × Value))

def keys (fields : List (String × Value)) :=
  (fields.map Prod.fst).mergeSort (fun a b => decide (a.toUTF8.data.toList ≤ b.toUTF8.data.toList))

def fetch (fields : List (String × Value)) (key : String) := (fields.lookup key)

private def appendItems (visit : α → String → Option String) (mark acc : String) : List α → Option String
  | [] => some acc
  | h::t => do
    let next ← visit h (acc ++ mark)
    appendItems visit "," next t

private def separated (mark : String) : List String → String
  | [] => ""
  | x::xs => mark ++ x ++ separated "," xs

private theorem items (visit : α → String → Option String) (text : α → Option String)
    (law : ∀ a acc, visit a acc = (text a).map (acc ++ ·)) (xs : List α) (mark acc : String) :
    appendItems visit mark acc xs = (xs.mapM text).map (fun ts => acc ++ separated mark ts) := by
  induction xs generalizing mark acc with
  | nil => simp [appendItems,separated]
  | cons x xs ih =>
    rw [appendItems,law,List.mapM_cons]
    cases text x <;> simp only [Option.map_none,Option.map_some]
    next => rfl
    next a =>
      change appendItems visit "," _ xs = _
      rw [ih]
      cases rest : xs.mapM text <;> simp [separated,String.append_assoc]

private theorem separated_eq (xs : List String) : separated "" xs = ",".intercalate xs := by
  induction xs with
  | nil => rfl
  | cons x xs =>
    cases xs with
    | nil => simp [separated]
    | cons y ys =>
      simp only [separated,String.empty_append,String.intercalate_cons_cons] at *
      rename_i ih
      simp [← ih,String.append_assoc]

/-- Each source array/object loop starts with no separator, then prefixes a comma.
Errors stop the loop and discard the unfinished output of to_canonical. -/
def write (fuel : Nat) (v : Value) (acc : String) : Option String :=
  match fuel with
  | 0 => none
  | n+1 => match v with
    | .null => some (acc ++ "null")
    | .bool b => some (acc ++ (if b then "true" else "false"))
    | .number z => (decimal z).map (acc ++ ·)
    | .string s => some (CanonicalStrings.write s acc)
    | .array xs => (appendItems (write n) "" (acc ++ "[") xs).map (· ++ "]")
    | .object fs => (appendItems (fun k out => do
        let v ← fetch fs k
        write n v (CanonicalStrings.write k out ++ ":")) "" (acc ++ "{") (keys fs)).map (· ++ "}")

/-- Tree rendering specifies the successful bytes and refusal, independent of
the writer's mutable prefix. A depth of five suffices for every certificate. -/
def render (fuel : Nat) (v : Value) : Option String :=
  match fuel with
  | 0 => none
  | n+1 => match v with
    | .null => some "null"
    | .bool b => some (if b then "true" else "false")
    | .number z => decimal z
    | .string s => some (quoted s)
    | .array xs => (xs.mapM (render n)).map array
    | .object fs => ((keys fs).mapM (fun k => do
        let v ← fetch fs k
        let text ← render n v
        return member k text)).map obj

theorem writer (fuel : Nat) (v : Value) (acc : String) :
    write fuel v acc = (render fuel v).map (acc ++ ·) := by
  induction fuel generalizing v acc with
  | zero => rfl
  | succ n ih =>
    cases v with
    | null | bool | number => rfl
    | string s => simp [write,render,CanonicalStrings.writer]
    | array xs =>
      rw [write,render,items _ _ ih]
      cases h : xs.mapM (render n) <;> simp [array,separated_eq,String.append_assoc]
    | object fs =>
      let entry := fun k => do
        let v ← fetch fs k
        let text ← render n v
        return member k text
      have law : ∀ k out, (do
          let v ← fetch fs k
          write n v (CanonicalStrings.write k out ++ ":")) = (entry k).map (out ++ ·) := by
        intro k out
        cases h : fetch fs k with
        | none => simp [entry,h]
        | some field =>
          simp only [h,Option.bind_some,bind,ih,CanonicalStrings.writer,entry]
          cases h' : render n field <;> simp [member,String.append_assoc]
      rw [write,render,items _ entry law]
      change (((keys fs).mapM entry).map _).map _ = (((keys fs).mapM entry).map _).map _
      cases h : (keys fs).mapM entry <;> simp [obj,separated_eq,String.append_assoc]

end NativeProof.SerdeValueWriter
