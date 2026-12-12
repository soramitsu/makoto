import audit.NativeProof.EvidenceEncoded

namespace NativeProof.EvidenceRoundtrip
open Lean EvidenceReplay EvidenceSource EvidenceEncoded

private def selector (s : Selector) := string (selectorName s)
private def unsigned (x : BitVec w) := natural x.toNat
private def hash (bs : Bytes) := string (EvidenceDigest.spelling bs)
private def row (xs : Weights) := list (xs.map unsigned)
private def optional (k : String) (f : α → Value) (xs : List α) : List EvidenceEncoded.Field :=
  if xs.isEmpty then [] else [member k (list (xs.map f))]

/-- Pair each emitted field spelling with the JSON value consumed under that
key. An empty optional field contributes no member to either projection. -/
private def fields (c : Cert) : List EvidenceEncoded.Field :=
  [member "base" (hash c.base)] ++ optional "components" selector c.parts ++ optional "cuts" unsigned c.cuts ++
  [member "goal" (hash c.goal),member "id" (string c.id)] ++
  (if c.prepared then [member "prepared" ("true",.bool true)] else []) ++ [member "profile" (string c.profile)] ++
  optional "steps" step c.steps ++ [member "translation" (selector c.translation),
    member "weights" (list (c.weights.map row))]

def text (c : Cert) := (object (fields c)).1

private theorem optional_text (k : String) (f : α → Value) (xs : List α) :
    (optional k f xs).map Prod.fst = EvidenceWire.optional k (fun x => (f x).1) xs := by
  cases xs <;> simp [optional,EvidenceWire.optional,member,list,List.map_map,Function.comp_def]

private theorem optional_json (k : String) (f : α → Value) (xs : List α) :
    (optional k f xs).map Prod.snd = EvidenceFields.optional k (fun x => (f x).2) xs := by
  cases xs <;> simp [optional,EvidenceFields.optional,EvidenceFields.arrayValue,member,list,List.map_map,Function.comp_def]

theorem actual_bytes (c : Cert) : (text c).toUTF8.toList = EvidenceWire.render c := by
  cases flag : c.prepared <;> simp [flag,text,object,fields,EvidenceWire.render,List.map_append,optional_text,list,member,
    row,unsigned,natural,hash,EvidenceDigest.spelling,EvidenceWire.hashString,string,selector,step_text,
    List.map_map,Function.comp_def]

private theorem actual_json (c : Cert) : (object (fields c)).2 = EvidenceFields.asJson c := by
  cases flag : c.prepared <;> simp [flag,object,fields,EvidenceFields.asJson,optional_json,list,member,row,unsigned,natural,
    EvidenceFields.arrayValue,EvidenceFields.sel,EvidenceFields.hash,
    hash,string,selector,step_json,List.map_map,Function.comp_def]
  all_goals rfl

private theorem mapped (d : Nat) (f : α → Value) (xs : List α) (good : ∀ x ∈ xs, Valid d (f x)) :
    Valid (d+1) (list (xs.map f)) := by
  apply list_valid
  intro v hv
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
  exact good x hx

private theorem optional_valid (k : String) (f : α → Value) (xs : List α) (good : ∀ x ∈ xs, Valid d (f x)) :
    ∀ field ∈ optional k f xs, FieldValid (d+1) field := by
  unfold optional
  split
  · simp
  · intro field mem
    rw [List.mem_singleton.mp mem]
    exact member_valid _ _ (mapped d f xs good)

private theorem fields_valid (c : Cert) (weights : ∀ r ∈ c.weights, ∀ w ∈ r, w.toNat < 2^63) :
    ∀ f ∈ fields c, FieldValid 3 f := by
  have parts := optional_valid "components" selector c.parts (fun x _ => string_valid 2 (selectorName x))
  have cuts := optional_valid "cuts" unsigned c.cuts
    (fun x _ => natural_valid 2 x.toNat (Nat.lt_trans x.isLt (by decide)))
  have steps := optional_valid "steps" step c.steps (fun s _ => step_valid s)
  have rows := mapped 2 row c.weights (fun r hr => mapped 1 unsigned r fun w hw =>
    natural_valid _ _ (Nat.lt_trans (weights r hr w hw) (by decide)))
  have flag : ∀ f ∈ (if c.prepared then [member "prepared" ("true",.bool true)] else []),
      FieldValid 3 f := by
    cases c.prepared <;> simp only [Bool.false_eq_true, if_false, if_true, List.mem_singleton,
      List.not_mem_nil, false_implies, implies_true]
    intro f eq
    subst f
    exact member_valid _ _ (fun _ _ => ⟨⟨'t',['r','u','e'],rfl,by decide,by decide⟩,fun _ _ _ => rfl⟩)
  intro f hf
  simp only [fields,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with (((((((rfl | p) | z) | (rfl | rfl)) | prep) | rfl) | s) | (rfl | rfl))
  · exact member_valid _ _ (string_valid _ _)
  · exact parts _ p
  · exact cuts _ z
  · exact member_valid _ _ (string_valid _ _)
  · exact member_valid _ _ (string_valid _ _)
  · exact flag _ prep
  · exact member_valid _ _ (string_valid _ _)
  · exact steps _ s
  · exact member_valid _ _ (string_valid _ _)
  · exact member_valid _ _ rows

/-- All encoded arrays and objects fit in the parser's budget because they
are substrings of the original text. No per-row or per-step counts are assumed. -/
theorem parsed (c : Cert) (weights : ∀ r ∈ c.weights, ∀ w ∈ r, w.toNat < 2^63) :
    EvidenceRead.parse (text c) = some (EvidenceFields.asJson c) :=
  (object_complete (fields c) (fields_valid c weights)).trans (congrArg some (actual_json c))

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

private theorem utf8 (s : String) : String.fromUTF8? ⟨s.toUTF8.toList.toArray⟩ = some s := by
  rw [bytes_toList]
  simp [String.fromUTF8?,s.isValidUTF8]
  rfl

/-- Every encodable typed certificate is recovered from its actual bytes,
with the two SHA-256 fields at their specified width. -/
theorem read_canonical (c : Cert) (bytes : Bytes) (baseWidth : c.base.length = 32)
    (goalWidth : c.goal.length = 32) (encoded : EvidenceWire.canonical c = some bytes) :
    EvidenceRead.read bytes = some c := by
  by_cases good : (c.weights.all (fun r => r.all (fun w => w.toNat < 2^63))) = true
  · by_cases cap : (EvidenceWire.render c).length ≤ byteLimit
    · have eq : EvidenceWire.render c = bytes := by simpa [EvidenceWire.canonical,guard,good,cap] using encoded
      subst bytes
      have weights : ∀ r ∈ c.weights, ∀ w ∈ r, w.toNat < 2^63 := by simpa using good
      apply EvidenceFields.from_parse c _ (text c) baseWidth goalWidth cap _ (parsed c weights) encoded
      rw [← actual_bytes]
      exact utf8 _
    · simp [EvidenceWire.canonical,guard,good,cap] at encoded
      contradiction
  · simp [EvidenceWire.canonical,guard,good] at encoded
    contradiction

theorem read_iff_canonical (c : Cert) (bytes : Bytes) (baseWidth : c.base.length = 32)
    (goalWidth : c.goal.length = 32) :
    EvidenceRead.read bytes = some c ↔ EvidenceWire.canonical c = some bytes :=
  ⟨EvidenceRead.exact_bytes bytes c, read_canonical c bytes baseWidth goalWidth⟩

/-- The same canonical bytes cannot encode distinct certificates with SHA-256 digests. -/
theorem canonical_unique (a b : Cert) (bytes : Bytes)
    (aBase : a.base.length = 32) (aGoal : a.goal.length = 32)
    (bBase : b.base.length = 32) (bGoal : b.goal.length = 32)
    (left : EvidenceWire.canonical a = some bytes) (right : EvidenceWire.canonical b = some bytes) :
    a = b :=
  Option.some.inj ((read_canonical a bytes aBase aGoal left).symm.trans
    (read_canonical b bytes bBase bGoal right))

/-- A successful replay under any decoder binds its candidate to the concrete
reader on the same bytes. Replaying with that reader accepts the same goal. -/
theorem accepted_replay (read : Bytes → Option Cert) (R : Regenerate G) (kernel : Matrix → Weights → Bool)
    (expected : Expected) (goal : G) (bytes : Bytes) (baseWidth : expected.base.length = 32)
    (goalWidth : expected.goal.length = 32)
    (ok : accept read EvidenceWire.canonical R kernel expected goal bytes = some ()) :
    ∃ c bs, Accepted read EvidenceWire.canonical R kernel expected goal bytes c bs ∧
      EvidenceRead.read bytes = some c ∧
      accept EvidenceRead.read EvidenceWire.canonical R kernel expected goal bytes = some () := by
  obtain ⟨c,bs,h⟩ := accepted _ _ _ _ _ _ _ ok
  have base : c.base.length = 32 := (congrArg (fun e : Expected => e.base.length) h.identity).trans baseWidth
  have target : c.goal.length = 32 := (congrArg (fun e : Expected => e.goal.length) h.identity).trans goalWidth
  have decoded := read_canonical c bytes base target h.canonical
  refine ⟨c,bs,h,decoded,?_⟩
  simpa only [accept,decoded,h.decoded] using ok

open EvidenceWire

theorem last_byte (c : Cert) : (render c).getLast? = some 125 := by
  rw [← actual_bytes]
  unfold text EvidenceEncoded.object EvidenceWire.obj
  rw [bytes_toList]
  simp only [String.toUTF8_eq_toByteArray,String.toByteArray_append,ByteArray.toList_data_append, List.getLast?_append]
  rfl

theorem trailing_rejected (read : Bytes → Option Cert) (route : Regenerate G) (kernel : Matrix → Weights → Bool)
    (e : Expected) (g : G) (bytes : Bytes) (byte : UInt8) (different : byte ≠ 125) :
    accept read canonical route kernel e g (bytes ++ [byte]) = none := by
  cases h : accept read canonical route kernel e g (bytes ++ [byte]) with
  | none => rfl
  | some u =>
    cases u
    obtain ⟨c,_,_,wire,_⟩ := serialized _ _ _ _ _ _ h
    have last := congrArg List.getLast? wire
    rw [last_byte] at last
    simp at last
    exact False.elim (different last)

/-- A valid canonical object cannot be a strict byte prefix of another
canonical object. UTF-8 may use several bytes per character. -/
theorem prefix_free (a b : Cert) (suffix : Bytes)
    (aw : ∀ row ∈ a.weights, ∀ w ∈ row, w.toNat < 2^63)
    (bw : ∀ row ∈ b.weights, ∀ w ∈ row, w.toNat < 2^63)
    (same : render a ++ suffix = render b) : suffix = [] := by
  rw [← actual_bytes, ← actual_bytes, bytes_toList, bytes_toList] at same
  have bytes : (text a).toList.utf8Encode ++ ⟨suffix.toArray⟩ = (text b).toList.utf8Encode := by
    apply ByteArray.ext
    apply Array.toList_inj.mp
    simpa [String.toUTF8_eq_toByteArray,ByteArray.toList_data_append] using same
  obtain ⟨rest,chars⟩ := List.isPrefix_of_utf8Encode_append_eq_utf8Encode _ bytes
  let budget := (text b).length
  have room : (text a).length ≤ budget := by
    have ll := congrArg List.length chars
    simp [budget] at *
    omega
  have head := object_prefix (fields a) (fields_valid a aw) budget room rest
  have full := object_prefix (fields b) (fields_valid b bw) budget (Nat.le_refl _) []
  change EvidenceRead.jsonValue budget 4 ((text a).toList ++ rest) = some (_,rest) at head
  change EvidenceRead.jsonValue budget 4 ((text b).toList ++ []) = some (_,[]) at full
  rw [chars] at head
  rw [List.append_nil] at full
  have leftover := congrArg (fun r => r.map Prod.snd) (head.symm.trans full)
  have empty : rest = [] := by simpa using leftover
  have equal : text a = text b := by
    apply String.toList_inj.mp
    simpa [empty] using chars
  rw [equal] at same
  exact List.append_cancel_left (same.trans (List.append_nil _).symm)

/-- Appending any nonempty byte sequence to an accepted receipt is rejected,
even if the suffix looks like another valid object or is invalid UTF-8. The
second run may choose any decoder, routing function, kernel and original goal. -/
theorem extended_rejected (a : Cert) (bytes tail : Bytes) (nonempty : tail ≠ [])
    (canonicalBytes : canonical a = some bytes) (read : Bytes → Option Cert)
    (route : Regenerate G) (kernel : Matrix → Weights → Bool) (e : Expected) (g : G) :
    accept read canonical route kernel e g (bytes ++ tail) = none := by
  simp only [canonical,bind,Option.bind_eq_some_iff] at canonicalBytes
  obtain ⟨_,good,_,_,encoded⟩ := canonicalBytes
  have weights : ∀ row ∈ a.weights, ∀ w ∈ row, w.toNat < 2^63 := by simpa [guard] using good
  have eq := Option.some.inj encoded
  cases h : accept read canonical route kernel e g (bytes ++ tail) with
  | none => rfl
  | some u =>
    cases u
    obtain ⟨b,_,_,other,valid⟩ := serialized _ _ _ _ _ _ h
    exact False.elim (nonempty (prefix_free a b tail weights valid (by simpa [eq] using other)))

end NativeProof.EvidenceRoundtrip
