import audit.NativeProof.CanonicalStrings
import audit.NativeProof.EvidenceObjectOrder

namespace NativeProof.CanonicalCertificate
open EvidenceSource EvidenceReplay EvidenceWire EvidenceObjectOrder

/-- Append the first element and then a comma and each subsequent element,
as in the object and array branches of the canonical writer. -/
def delimited (left right : String) : List String → String
  | [] => left ++ right
  | first :: rest => rest.foldl (fun s x => s ++ "," ++ x) (left ++ first) ++ right

private theorem after_first (acc : String) (xs : List String) :
    xs.foldl (fun s x => s ++ "," ++ x) acc = acc ++ String.join (xs.map ("," ++ ·)) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons,ih]
    simp [String.append_assoc]

private theorem join_rest (x : String) (xs : List String) :
    x ++ String.join (xs.map ("," ++ ·)) = ",".intercalate (x :: xs) := by
  induction xs generalizing x with
  | nil => simp
  | cons y ys ih =>
    rw [String.intercalate_cons_cons,← ih y]
    simp [String.append_assoc]

theorem punctuation (l r : String) (xs : List String) :
    delimited l r xs = l ++ ",".intercalate xs ++ r := by
  cases xs with
  | nil => simp [delimited]
  | cons x xs => rw [delimited,after_first,String.append_assoc (s₁ := l) (s₂ := x),join_rest]

private def str (s : String) := CanonicalStrings.write s ""
private theorem quoted_value (s : String) : str s = quoted s := by simp [str,CanonicalStrings.writer]

def vec (f : α → String) (xs : List α) := delimited "[" "]" (xs.map f)
private theorem vector (f : α → String) (xs : List α) : vec f xs = array (xs.map f) := punctuation _ _ _

private def memberText (s v : String) := str s ++ ":" ++ v
private def record (members : List String) := delimited "{" "}" members

private def fitsInt (z : Int) := -(2^63) ≤ z ∧ z < 2^63

private theorem u16 (x : BitVec 16) : fitsInt x.toNat := by
  have h := x.isLt
  change x.toNat < 65536 at h
  unfold fitsInt
  omega

private theorem i16 (x : BitVec 16) : fitsInt x.toInt := by
  have lo := x.le_toInt
  have hi := x.toInt_lt
  change -32768 ≤ x.toInt at lo
  change x.toInt < 32768 at hi
  unfold fitsInt
  omega

theorem cut_fits (x : BitVec 32) : -(2^63 : Int) ≤ x.toNat ∧ (x.toNat : Int) < 2^63 := by
  have h := x.isLt
  change x.toNat < 4294967296 at h
  omega

/-- Every number constructed by the externally tagged step serializer already
fits the canonical writer's signed-only number branch. -/
theorem step_fits (s : Step) :
    match (stepEncoding s).2 with
    | some (.num z) => fitsInt z
    | some (.pair a b) => fitsInt a ∧ fitsInt b
    | _ => True := by
  cases s <;> first | trivial | exact u16 _ | exact i16 _ | exact ⟨u16 _,u16 _⟩

private def renderedStep (s : Step) := match stepEncoding s with
  | (tag,none) => str tag
  | (tag,some (.text p)) => record [memberText tag (str p)]
  | (tag,some (.num z)) => record [memberText tag (toString z)]
  | (tag,some (.pair a b)) => record [memberText tag (vec toString [a,b])]

private theorem step (s : Step) : renderedStep s = stepJSON s := by
  unfold renderedStep stepJSON
  obtain ⟨tag,arg⟩ := stepEncoding s
  cases arg with
  | none => exact quoted_value _
  | some p =>
    cases p <;> simp [record,memberText,punctuation,vector,quoted_value,member,obj]

/-- JSON integers are emitted only if representable as a signed 64-bit value.
Of the typed fields, only witness weights can exceed the positive limit. -/
def checkedWords : List (BitVec 64) → Option (List String)
  | [] => some []
  | w :: ws => if w.toNat < 2^63 then (checkedWords ws).map (toString w.toNat :: ·) else none

private theorem checked_row (xs : List (BitVec 64)) : checkedWords xs =
    if xs.all (fun w => w.toNat < 2^63) then some (xs.map fun w => toString w.toNat) else none := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [checkedWords,ih]
    by_cases word : x.toNat < 2^63 <;> cases row : xs.all (fun w => w.toNat < 2^63) <;>
      simp [word,row]

def checkedMatrix : List Weights → Option (List String)
  | [] => some []
  | row :: rs => do
    let words ← checkedWords row
    let rest ← checkedMatrix rs
    return delimited "[" "]" words :: rest

private theorem checked_rows (rs : List Weights) : checkedMatrix rs =
    if rs.all (fun r => r.all (fun w => w.toNat < 2^63))
    then some (rs.map (fun r => array (r.map fun w => toString w.toNat))) else none := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [checkedMatrix,checked_row,ih]
    cases a : r.all (fun w => w.toNat < 2^63) <;>
      cases b : rs.all (fun r => r.all (fun w => w.toNat < 2^63)) <;>
      simp [a,b,punctuation,array]

def field (c : Cert) (rows : List String) : Key → String
  | .base => str (EvidenceDigest.spelling c.base)
  | .goal => str (EvidenceDigest.spelling c.goal)
  | .id => str c.id | .profile => str c.profile
  | .components => vec (fun s => str (selectorName s)) c.parts
  | .prepared => if c.prepared then "true" else "false"
  | .steps => vec renderedStep c.steps
  | .cuts => vec (fun w => toString w.toNat) c.cuts
  | .translation => str (selectorName c.translation)
  | .weights => delimited "[" "]" rows

private theorem field_text (c : Cert) (k : Key) : field c (c.weights.map (fun r => array (r.map fun w => toString w.toNat))) k =
    memberValue c k := by
  have steps : renderedStep = stepJSON := funext step
  cases k <;> simp [field,memberValue,quoted_value,vector,steps,punctuation,array,EvidenceDigest.hash_quoted]

def encode (c : Cert) (keys : List Key) : Option Bytes := do
  let rows ← checkedMatrix c.weights
  let fields := (keys.mergeSort bytesLE).map (fun k => memberText (name k) (field c rows k))
  let bytes := (record fields).toUTF8.toList
  guard (bytes.length ≤ byteLimit)
  return bytes

/-- Starting from the typed fields of the Rust schema, arbitrary map iteration
order, signed-only integer formatting and the byte cap give exactly the
canonical writer used by the concrete reader, including refusal. -/
theorem canonical_writer (c : Cert) (ks : List Key) (keys : ks.Perm (visible c)) :
    encode c ks = EvidenceWire.canonical c := by
  unfold encode EvidenceWire.canonical
  rw [checked_rows]
  cases valid : c.weights.all (fun r => r.all (fun w => w.toNat < 2^63)) with
  | false => rfl
  | true =>
    have bytes := object_bytes c ks keys
    let rows := c.weights.map (fun r => array (r.map fun w => toString w.toNat))
    have written : (record ((ks.mergeSort bytesLE).map (fun k => memberText (name k) (field c rows k)))).toUTF8.toList = render c := by
      change (delimited "{" "}" _).toUTF8.toList = _
      rw [punctuation]
      change (obj _).toUTF8.toList = _
      dsimp only [rows]
      simp only [field_text,memberText,quoted_value]
      exact bytes
    change (do
      let bs := (record ((ks.mergeSort bytesLE).map (fun k => memberText (name k) (field c rows k)))).toUTF8.toList
      guard (bs.length ≤ byteLimit)
      some bs) = _
    rw [written]
    rfl

/-- Direct connection from the sorted writer's output to the concrete byte
reader with both SHA fields at the protocol's required width. -/
theorem decoded (c : Cert) (ks : List Key) (keys : ks.Perm (visible c)) (bytes : Bytes)
    (base : c.base.length = 32) (goal : c.goal.length = 32) (ok : encode c ks = some bytes) :
    EvidenceRead.read bytes = some c :=
  EvidenceRoundtrip.read_canonical c bytes base goal ((canonical_writer c ks keys).symm.trans ok)

end NativeProof.CanonicalCertificate
