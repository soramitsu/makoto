import CoreVCNativeShort
import CoreVCNativeReplay

/-! Reassociate the direct wire writer in lists of bytes to keep individual
kernel reductions small, with a proof against the unchanged serializer. -/
namespace Makoto.S1.CoreVC.Native.ShortWire
open NativeProof EvidenceWire EvidenceReplay EvidenceSource
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

-- The list projection used in EvidenceRoundtrip is private.
private theorem bytes_toList (bs : ByteArray) : bs.toList = bs.data.toList := by
  let rec go (i : Nat) (r : List UInt8) :
      ByteArray.toList.loop bs i r = r.reverse ++ bs.data.toList.drop i := by
    rw [ByteArray.toList.loop]
    split
    next h =>
      have hi : i < bs.data.toList.length := h
      have value : bs.get! i = bs.data.toList[i] := by
        cases bs with
        | mk a =>
          simp [ByteArray.get!,getElem!_pos (c := a) (i := i) h]
          rfl
      rw [go (i+1) (bs.get! i :: r), List.reverse_cons, List.append_assoc, List.singleton_append,
        value, List.getElem_cons_drop]
    next h =>
      have bound : bs.data.toList.length ≤ i := Nat.le_of_not_lt h
      simp [List.drop_eq_nil_of_le bound]
  termination_by bs.size - i
  simpa [ByteArray.toList] using go 0 []

def bytes (s : String) := s.toByteArray.data.toList

theorem append (s t : String) : bytes (s ++ t) = bytes s ++ bytes t := by
  simp only [bytes,String.toByteArray_append,ByteArray.toList_data_append]

def commas : List Bytes → Bytes
  | [] => []
  | [x] => x
  | x :: y :: ys => x ++ [44] ++ commas (y :: ys)

private theorem commas_eq (xs : List String) :
    bytes (",".intercalate xs) = commas (xs.map bytes) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => rw [String.intercalate_singleton]; rfl
    | cons b bs => rw [String.intercalate_cons_cons,append,append,ih]; rfl

private theorem joined (xs : List String) :
    bytes (String.join xs) = xs.flatMap bytes := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [String.join_cons,append,ih]; rfl

/-- Escape each character with the existing writer, including every
non-ASCII scalar and every control-character escape. -/
def quote (xs : List Char) := [34] ++ (xs.map EvidenceWire.escape).flatMap bytes ++ [34]

theorem quote_eq (s : String) : bytes (quoted s) = quote s.toList := by
  rw [quoted,append,append,joined]
  rfl

def hash (bs : Bytes) := quote ("sha256:".toList ++
  (bs.map fun b => byteHex b.toNat).flatMap String.toList)

private theorem hash_eq (bs : Bytes) : bytes (hashString bs) = hash bs := by
  rw [hashString,quote_eq,String.toList_append,String.toList_join]
  rfl

def arrayBytes (xs : List Bytes) := [91] ++ commas xs ++ [93]
def pair (name : String) (value : Bytes) := quote name.toList ++ [58] ++ value

private theorem arrayBytes_eq (xs : List String) : bytes (array xs) = arrayBytes (xs.map bytes) := by
  rw [array,append,append,commas_eq]
  rfl

private theorem pair_eq (name value : String) : bytes (member name value) = pair name (bytes value) := by
  rw [member,append,append,quote_eq]
  rfl

def emit (e : Expected) (ws : List Weights) : Bytes :=
  [123] ++ commas [pair "base" (hash e.base), pair "goal" (hash e.goal),
    pair "id" (quote e.id.toList),pair "profile" (quote e.profile.toList),
    pair "translation" (quote (selectorName .direct).toList),
    pair "weights" (arrayBytes (ws.map fun row =>
      arrayBytes (row.map fun w => bytes (toString w.toNat))))] ++ [125]

theorem emitted (e : Expected) (ws : List Weights) :
    render (direct e ws) = emit e ws := by
  unfold render
  rw [bytes_toList,String.toUTF8_eq_toByteArray]
  change bytes (obj _) = _
  simp only [obj,append,commas_eq,pair_eq,hash_eq,quote_eq,arrayBytes_eq,direct,
    EvidenceWire.optional,List.isEmpty_nil,↓reduceIte,Bool.false_eq_true,List.append_nil,List.cons_append,
    List.nil_append,List.map_cons,List.map_nil,List.map_map,Function.comp_def]
  rfl

theorem canonical {e : Expected} {ws : List Weights} {raw : Bytes}
    (range : ws.all (fun row => row.all (fun w => w.toNat < 2^63)) = true)
    (limit : raw.length ≤ byteLimit) (eq : emit e ws = raw) :
    EvidenceWire.canonical (direct e ws) = some raw := by
  unfold EvidenceWire.canonical
  rw [emitted,eq]
  simp [direct,range,guard,limit]

def verify (f : Nat) (p : Option (Nat × Branches)) (ws : List Weights) : Option Unit := do
  let ms ← pack p
  guard (!ms.isEmpty && ms.length == ws.length)
  guard ((ms.zip ws).all (fun (b,w) => ShortReplay.quick f b w))

theorem replay {e : Expected} {ws : List Weights} {raw : Bytes}
    {k : DirectAffineGoal.Kernel} {f : Nat} {p : Option (Nat × Branches)}
    (routed : original raw = some (direct e ws))
    (wire : EvidenceWire.canonical (direct e ws) = some raw)
    (limit : raw.length ≤ byteLimit)
    (verified : verify f p ws = some ()) :
    MixedReceipt.replayPrepared p k f original e raw = some () := by
  unfold MixedReceipt.replayPrepared
  apply ShortReplay.sufficient
  unfold accept
  rw [routed]
  have fields : identityFields.all (matchesField (direct e ws).toExpected e) = true := by
    simp [identityFields,matchesField,direct]
  simp only [guard,if_pos limit,Option.bind_eq_bind,Option.pure_def,Option.bind_some,
    fields,↓reduceIte,wire,beq_self_eq_true]
  cases p with
  | none => exact verified
  | some pair => cases pair; exact verified

theorem reject {e expected : Expected} {ws : List Weights} {raw : Bytes}
    {k : DirectAffineGoal.Kernel} {f : Nat} {p : Option (Nat × Branches)}
    (routed : original raw = some (direct e ws)) (bad : e.id ≠ expected.id) :
    MixedReceipt.replayPrepared p k f original expected raw = none := by
  cases h : MixedReceipt.replayPrepared p k f original expected raw with
  | none => rfl
  | some result =>
    cases result
    obtain ⟨c,_,_,read,fields,_⟩ := MixedReceipt.prepared_contents _ _ _ _ _ _ h
    rw [routed] at read
    cases read
    exact False.elim (bad (congrArg Expected.id fields))

#print axioms replay
#print axioms reject

end Makoto.S1.CoreVC.Native.ShortWire
