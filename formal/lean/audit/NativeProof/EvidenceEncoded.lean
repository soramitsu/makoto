import audit.NativeProof.EvidenceNumericToken
import audit.NativeProof.EvidenceFields
import audit.NativeProof.EvidenceLimits

namespace NativeProof.EvidenceEncoded
open Lean EvidenceRead EvidenceCollections EvidenceSource

/-- A value and its original spelling travel together so that the budget
of the complete input also bounds each nested member and array. -/
abbrev Value := String × Json
abbrev Field := String × (String × Json)
def Valid (depth : Nat) (x : Value) := ∀ budget, x.1.length ≤ budget →
  Token (jsonValue budget depth) x.1 x.2
def FieldValid (depth : Nat) (x : Field) := ∀ budget, x.1.length ≤ budget →
  Token (memberValue (jsonValue budget depth)) x.1 x.2

def string (s : String) : Value := (EvidenceWire.quoted s,.str s)
def natural (n : Nat) : Value := (toString n,EvidenceStep.integerValue n)
def integer (z : Int) : Value := (toString z,EvidenceStep.integerValue z)
def list (xs : List Value) : Value := (EvidenceWire.array (xs.map Prod.fst),.arr (xs.map Prod.snd).toArray)
def member (k : String) (x : Value) : Field := (EvidenceWire.member k x.1,(k,x.2))
def object (xs : List Field) : Value := (EvidenceWire.obj (xs.map Prod.fst),Json.mkObj (xs.map Prod.snd))

theorem string_valid (d : Nat) (s : String) : Valid d (string s) :=
  fun b _ => string_token b d s
theorem natural_valid (d n : Nat) (fits : n < 10^19) : Valid d (natural n) :=
  fun b _ => EvidenceNumericToken.natural_token b d n fits
theorem integer_valid (d : Nat) (z : Int) (fits : z.natAbs < 10^19) : Valid d (integer z) :=
  fun b _ => EvidenceNumericToken.integer_token b d z fits

theorem list_valid (d : Nat) (xs : List Value) (good : ∀ x ∈ xs, Valid d x) :
    Valid (d+1) (list xs) := by
  intro b room
  have size := EvidenceLimits.array_count (xs.map Prod.fst)
  apply array_token _ _ _ (by simpa using Nat.le_trans size room)
  intro x hx
  exact good x hx b (Nat.le_trans (EvidenceLimits.array_element (xs.map Prod.fst) x.1 (List.mem_map_of_mem hx)) room)

theorem member_valid (k : String) (v : Value) (good : Valid d v) : FieldValid d (member k v) :=
  fun b room => member_token _ k v.1 v.2 (good b (Nat.le_trans (EvidenceLimits.member_value k v.1) room))

private theorem object_inputs (xs : List Field) (good : ∀ x ∈ xs, FieldValid d x) (b : Nat)
    (room : (object xs).1.length ≤ b) : xs.length ≤ b ∧
    ∀ x ∈ xs, Token (memberValue (jsonValue b d)) x.1 x.2 :=
  ⟨by simpa using Nat.le_trans (EvidenceLimits.object_count (xs.map Prod.fst)) room,
   fun x hx => good x hx b (Nat.le_trans (EvidenceLimits.object_element (xs.map Prod.fst) x.1 (List.mem_map_of_mem hx)) room)⟩

theorem object_valid (xs : List Field) (good : ∀ x ∈ xs, FieldValid d x) : Valid (d+1) (object xs) := by
  intro b room
  obtain ⟨bounded,items⟩ := object_inputs _ good b room
  exact object_token _ _ _ bounded items

/-- A complete object consumes precisely its own characters, independently
of any text after its closing brace. -/
theorem object_prefix (xs : List Field) (good : ∀ x ∈ xs, FieldValid 3 x)
    (budget : Nat) (room : (object xs).1.length ≤ budget) (tail : Input) :
    jsonValue budget 4 ((object xs).1.toList ++ tail) = some ((object xs).2,tail) := by
  obtain ⟨bounded,items⟩ := object_inputs _ good budget room
  exact object_eq budget 3 xs bounded items tail

theorem object_complete (xs : List Field) (good : ∀ x ∈ xs, FieldValid 3 x) :
    parse (object xs).1 = some (object xs).2 := by
  let b := (object xs).1.toList.length
  obtain ⟨bounded,items⟩ := object_inputs _ good b (by simp [b])
  have hit := object_eq b 3 xs bounded items []
  simp only [List.append_nil] at hit
  simp only [parse]
  rw [show jsonValue (object xs).1.toList.length 4 (object xs).1.toList = some ((object xs).2,[]) from hit]
  rfl

def payload : Payload → Value
  | .text s => string s
  | .num z => integer z
  | .pair a b => list [natural a,natural b]

def step (s : Step) : Value :=
  let (tag,arg) := stepEncoding s
  match arg with
  | none => string tag
  | some v => object [member tag (payload v)]

theorem step_text (s : Step) : (step s).1 = EvidenceWire.stepJSON s := by
  unfold step EvidenceWire.stepJSON
  obtain ⟨tag,arg⟩ := stepEncoding s
  cases arg with
  | none => rfl
  | some p => cases p <;> rfl

theorem step_json (s : Step) : (step s).2 = EvidenceStep.asJson s := by
  unfold step EvidenceStep.asJson
  obtain ⟨tag,arg⟩ := stepEncoding s
  cases arg with
  | none => rfl
  | some p => cases p <;> rfl

private def Fits : Payload → Prop
  | .text _ => True | .num z => z.natAbs < 10^19 | .pair a b => a < 10^19 ∧ b < 10^19

private theorem u16 (v : BitVec 16) : v.toNat < 10^19 :=
  Nat.lt_trans v.isLt (by decide)

private theorem i16 (v : BitVec 16) : v.toInt.natAbs < 10^19 := by
  have lo := v.le_toInt
  have hi := v.toInt_lt
  change -32768 ≤ v.toInt at lo
  change v.toInt < 32768 at hi
  omega

private theorem payload_fits (s : Step) (v : Payload) (obs : (stepEncoding s).2 = some v) : Fits v := by
  cases s <;> simp only [stepEncoding,Option.some.injEq] at obs <;> first | contradiction | subst v
  all_goals first | trivial | exact u16 _ | exact i16 _ | exact ⟨u16 _,u16 _⟩

private theorem payload_valid (v : Payload) (h : Fits v) : Valid 1 (payload v) := by
  cases v with
  | text s => exact string_valid _ _
  | num z => exact integer_valid _ _ h
  | pair a b =>
    apply list_valid 0
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact natural_valid _ _ h.1
    · rw [List.mem_singleton.mp hx]; exact natural_valid _ _ h.2

theorem step_valid (s : Step) : Valid 2 (step s) := by
  unfold step
  generalize h : stepEncoding s = pair
  obtain ⟨tag,arg⟩ := pair
  cases arg with
  | none => exact string_valid _ _
  | some v =>
    apply object_valid
    intro x hx
    rw [List.mem_singleton.mp hx]
    exact member_valid _ _ (payload_valid v (payload_fits s v (by rw [h])))

end NativeProof.EvidenceEncoded
