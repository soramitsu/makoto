import Std.Data.TreeMap.Raw.Lemmas
import audit.NativeProof.EvidenceDigest
import audit.NativeProof.EvidenceStep

namespace NativeProof.EvidenceFields
open Lean EvidenceRead EvidenceSource EvidenceReplay

def arrayValue (f : α → Json) (xs : List α) : Json := .arr ((xs.map f).toArray)
def sel (s : Selector) : Json := .str (selectorName s)
def num (x : BitVec w) : Json := EvidenceStep.integerValue x.toNat
def hash (bs : Bytes) : Json := .str (EvidenceDigest.spelling bs)

def optional (name : String) (f : α → Json) (xs : List α) : List (String × Json) :=
  if xs.isEmpty then [] else [(name,arrayValue f xs)]

/-- All keys and omitted empty arrays have the order of the canonical writer. -/
def asJson (c : Cert) : Json := Json.mkObj (
  [("base",hash c.base)] ++ optional "components" sel c.parts ++ optional "cuts" num c.cuts ++
  [("goal",hash c.goal),("id",.str c.id)] ++
  (if c.prepared then [("prepared",.bool true)] else []) ++ [("profile",.str c.profile)] ++
  optional "steps" EvidenceStep.asJson c.steps ++
  [("translation",sel c.translation),("weights",arrayValue (arrayValue num) c.weights)])

private def present (f : α → Json) (xs : List α) :=
  if xs.isEmpty then none else some (arrayValue f xs)

private structure Fields (j : Json) (c : Cert) : Prop where
  profile : field j "profile" = some (.str c.profile)
  base : field j "base" = some (hash c.base)
  id : field j "id" = some (.str c.id)
  goal : field j "goal" = some (hash c.goal)
  translation : field j "translation" = some (sel c.translation)
  parts : field j "components" = present sel c.parts
  cuts : field j "cuts" = present num c.cuts
  steps : field j "steps" = present EvidenceStep.asJson c.steps
  prepared : preparedFlag j = c.prepared
  weights : field j "weights" = some (arrayValue (arrayValue num) c.weights)

/-- Lean's object reader returns the last occurrence of a key. Reduce it
to a single scan so the kernel need not rebuild a balanced tree for each
of the optional-field combinations. -/
private def collect (k : String) (prev : Option Json) (pair : String × Json) :=
  if pair.1 = k then some pair.2 else prev

private theorem lookup_aux (k : String) (xs : List (String × Json))
    (t : Std.TreeMap.Raw String Json compare) (ok : t.WF) :
    (t.insertMany xs)[k]? = xs.foldl (collect k) t[k]? := by
  induction xs generalizing t with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨key,val⟩ := a
    rw [Std.TreeMap.Raw.insertMany_cons, ih _ ok.insert,
        Std.TreeMap.Raw.getElem?_insert ok, List.foldl_cons]
    simp only [collect, Std.compare_eq_iff_eq]

private theorem lookup (xs : List (String × Json)) (k : String) :
    field (Json.mkObj xs) k = xs.foldl (collect k) none := by
  have h : (Std.TreeMap.Raw.ofList xs compare).get? k = xs.foldl (collect k) none := by
    rw [Std.TreeMap.Raw.ofList_eq_insertMany_empty]
    exact lookup_aux k xs ∅ Std.TreeMap.Raw.WF.emptyc
  unfold field Json.mkObj
  rw [Json.getObjVal?, h]
  cases xs.foldl (collect k) none <;> rfl

set_option maxHeartbeats 3000000 in
private theorem fields (c : Cert) : Fields (asJson c) c := by
  cases c with
  | mk e t ps cs ss ws flag =>
    cases ps <;> cases cs <;> cases ss <;> cases flag <;> constructor <;>
      simp only [preparedFlag,asJson,lookup] <;> rfl

private theorem list_inverse (f : α → Json) (r : Json → Option α)
    (inverse : ∀ a, r (f a) = some a) (xs : List α) :
    readList r (arrayValue f xs) = some xs := by
  change (xs.map f).mapM r = some xs
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [List.mapM_cons,inverse,ih]

private theorem opt_inverse (f : α → Json) (r : Json → Option α)
    (inverse : ∀ a, r (f a) = some a) (xs : List α) (j : Json) (k : String)
    (atKey : field j k = present f xs) : optionalList j k r = some xs := by
  cases xs with
  | nil => simp [optionalList,atKey,present]
  | cons a xs =>
    simpa [optionalList,atKey,present] using list_inverse f r inverse (a::xs)

private def selectValue (j : Json) := j.getStr?.toOption >>= selector
private theorem selector_ok (s : Selector) : selectValue (sel s) = some s := selector_inverse s

theorem fields_inverse (c : Cert) (baseWidth : c.base.length = 32) (goalWidth : c.goal.length = 32) :
    readFields (asJson c) = some c := by
  obtain ⟨p,b,i,g,t,ps,cs,ss,flag,ws⟩ := fields c
  have parts := opt_inverse sel selectValue selector_ok c.parts _ _ ps
  have cuts := opt_inverse num (unsigned 32) EvidenceStep.unsigned_inverse c.cuts _ _ cs
  have steps := opt_inverse EvidenceStep.asJson step EvidenceStep.step_inverse c.steps _ _ ss
  have weights := list_inverse (arrayValue num) (readList (unsigned 64))
    (list_inverse num (unsigned 64) EvidenceStep.unsigned_inverse) c.weights
  have hb := EvidenceDigest.digest_roundtrip _ baseWidth
  have hg := EvidenceDigest.digest_roundtrip _ goalWidth
  unfold readFields
  rw [p,b,i,g,t,ws,flag]
  change (do
    let base ← digest (hash c.base)
    let goal ← digest (hash c.goal)
    let tr ← selector (selectorName c.translation)
    let parts ← optionalList (asJson c) "components" selectValue
    let cuts ← optionalList (asJson c) "cuts" (unsigned 32)
    let steps ← optionalList (asJson c) "steps" step
    let weights ← readList (readList (unsigned 64)) (arrayValue (arrayValue num) c.weights)
    return (⟨⟨c.profile,base,c.id,goal⟩,tr,parts,cuts,steps,weights,c.prepared⟩ : Cert)) = some c
  rw [show digest (hash c.base) = some c.base from hb, show digest (hash c.goal) = some c.goal from hg,
      selector_inverse,parts,cuts,steps,weights]
  rfl

/-- On canonical bytes, the only remaining input to typed reconstruction is
the syntax tree produced by tokenizing the text at the certificate boundary. -/
theorem from_parse (c : Cert) (bytes : Bytes) (text : String) (baseWidth : c.base.length = 32)
    (goalWidth : c.goal.length = 32) (bounded : bytes.length ≤ byteLimit)
    (utf8 : String.fromUTF8? ⟨bytes.toArray⟩ = some text)
    (parsed : parse text = some (asJson c)) (encoded : EvidenceWire.canonical c = some bytes) :
    EvidenceRead.read bytes = some c := by
  simp [EvidenceRead.read,bounded,guard,utf8,parsed,fields_inverse c baseWidth goalWidth,encoded]

end NativeProof.EvidenceFields
