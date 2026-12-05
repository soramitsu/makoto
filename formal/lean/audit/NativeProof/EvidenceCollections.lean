import audit.NativeProof.EvidenceString
import Init.Data.String.Lemmas.Intercalate

namespace NativeProof.EvidenceCollections
open Lean EvidenceRead

/-- A canonical member or value starts with a non-closing character and
leaves the first delimiter (and every byte after it) for its caller. -/
structure Token (p : Parser α) (s : String) (a : α) : Prop where
  start : ∃ c tail, s.toList = c :: tail ∧ c ≠ ']' ∧ c ≠ '}'
  run : ∀ mark rest, mark = ',' ∨ mark = ']' ∨ mark = '}' →
    p (s.toList ++ mark :: rest) = some (a,mark :: rest)

private def joined (xs : List (String × α)) := ",".intercalate (xs.map Prod.fst)

private theorem items (p : Parser α) (close : Char) (closing : close = ']' ∨ close = '}')
    (head : String × α) (xs : List (String × α)) (tail : Input) (rev : List α) (fuel : Nat)
    (space : xs.length < fuel) (valid : ∀ x ∈ head :: xs, Token p x.1 x.2) :
    elements p close fuel ((joined (head :: xs)).toList ++ close :: tail) rev =
      some (rev.reverse ++ (head :: xs).map Prod.snd,tail) := by
  induction xs generalizing head rev fuel with
  | nil =>
    cases fuel with
    | zero => simp at space
    | succ fuel =>
      have ran := (valid head (by simp)).run close tail (Or.inr closing)
      simp [elements,joined,String.intercalate_singleton,ran]
  | cons x xs ih =>
    cases fuel with
    | zero => simp at space
    | succ fuel =>
      have next := (valid head (by simp)).run ','
        ((joined (x :: xs)).toList ++ close :: tail) (Or.inl rfl)
      have bounded : xs.length < fuel := by simp at space; omega
      have more : ∀ y ∈ x :: xs, Token p y.1 y.2 := fun y hy => valid y (List.mem_cons_of_mem _ hy)
      have step := ih x (head.2::rev) fuel bounded more
      have comma : ',' ≠ close := by rcases closing with rfl|rfl <;> decide
      have text : (joined (head :: x :: xs)).toList ++ close :: tail =
          head.1.toList ++ ',' :: ((joined (x :: xs)).toList ++ close :: tail) := by
        simp [joined,String.intercalate_cons_cons,String.toList_append,List.append_assoc]
      rw [text,elements,next]
      simpa [comma,guard,List.append_assoc] using step

theorem collected (p : Parser α) (close : Char) (closing : close = ']' ∨ close = '}')
    (xs : List (String × α)) (budget : Nat) (space : xs.length ≤ budget) (tail : Input)
    (valid : ∀ x ∈ xs, Token p x.1 x.2) :
    collection budget p close ((joined xs).toList ++ close :: tail) =
      some (xs.map Prod.snd,tail) := by
  cases xs with
  | nil => simp [joined,collection]
  | cons head xs =>
    obtain ⟨c,cs,hc,br,curly⟩ := (valid head (by simp)).start
    have first : ∃ rest, (joined (head::xs)).toList ++ close :: tail = c :: rest := by
      cases xs with
      | nil => simp [joined,hc]
      | cons x xs => simp [joined,String.intercalate_cons_cons,String.toList_append,hc]
    obtain ⟨rest,he⟩ := first
    have hne : c ≠ close := by rcases closing with rfl|rfl <;> assumption
    have hr := items p close closing head xs tail [] budget (by simp at space; omega) valid
    rw [he] at hr ⊢
    simpa [collection,hne] using hr

theorem array_eq (budget depth : Nat) (xs : List (String × Json)) (enough : xs.length ≤ budget)
    (valid : ∀ x ∈ xs, Token (jsonValue budget depth) x.1 x.2) (tail : Input) :
    jsonValue budget (depth+1) ((EvidenceWire.array (xs.map Prod.fst)).toList ++ tail) =
      some (.arr ((xs.map Prod.snd).toArray),tail) := by
  have src : (EvidenceWire.array (xs.map Prod.fst)).toList ++ tail =
      '[' :: ((joined xs).toList ++ ']' :: tail) := by
    simp only [EvidenceWire.array,joined,String.toList_append,List.append_assoc,
      String.reduceToList,List.cons_append,List.nil_append]
  rw [src]
  change (do
    let (vals, rest) ← collection budget (jsonValue budget depth) ']'
      ((joined xs).toList ++ ']' :: tail)
    return (Json.arr vals.toArray,rest)) = _
  rw [collected _ _ (Or.inl rfl) _ _ enough _ valid]
  rfl

/-- The value's decoder sees the exact delimiter following the member. -/
theorem member_token (p : Parser Json) (key text : String) (v : Json) (hv : Token p text v) :
    Token (memberValue p) (EvidenceWire.member key text) (key,v) := by
  have quoted : ∃ cs, (EvidenceWire.quoted key).toList = '"' :: cs := by
    simp [EvidenceWire.quoted,String.toList_append]
  obtain ⟨cs,head⟩ := quoted
  constructor
  · refine ⟨'"',cs ++ ':' :: text.toList,?_,by decide,by decide⟩
    simp [EvidenceWire.member,String.toList_append,head,List.append_assoc]
  · intro mark tail bound
    have expr : (EvidenceWire.member key text).toList ++ mark :: tail =
        (EvidenceWire.quoted key).toList ++ ':' :: (text.toList ++ mark :: tail) := by
      simp [EvidenceWire.member,String.toList_append,List.append_assoc]
    rw [expr,memberValue,EvidenceString.quoted_roundtrip]
    change (p (text.toList ++ mark :: tail) >>= fun (v,rest) => some ((key,v),rest)) = _
    rw [hv.run mark tail bound]
    rfl

theorem object_eq (budget depth : Nat) (xs : List (String × (String × Json))) (enough : xs.length ≤ budget)
    (valid : ∀ x ∈ xs, Token (memberValue (jsonValue budget depth)) x.1 x.2) (tail : Input) :
    jsonValue budget (depth+1) ((EvidenceWire.obj (xs.map Prod.fst)).toList ++ tail) =
      some (Json.mkObj (xs.map Prod.snd),tail) := by
  have src : (EvidenceWire.obj (xs.map Prod.fst)).toList ++ tail =
      '{' :: ((joined xs).toList ++ '}' :: tail) := by
    simp only [EvidenceWire.obj,joined,String.toList_append,List.append_assoc,
      String.reduceToList,List.cons_append,List.nil_append]
  rw [src]
  change (do
    let (vals, rest) ← collection budget (memberValue (jsonValue budget depth)) '}'
      ((joined xs).toList ++ '}' :: tail)
    return (Json.mkObj vals,rest)) = _
  rw [collected _ _ (Or.inr rfl) _ _ enough _ valid]
  rfl

theorem string_token (budget depth : Nat) (s : String) :
    Token (jsonValue budget depth) (EvidenceWire.quoted s) (.str s) := by
  obtain ⟨cs,head⟩ : ∃ cs, (EvidenceWire.quoted s).toList = '"' :: cs := by
    simp [EvidenceWire.quoted,String.toList_append]
  constructor
  · exact ⟨'"',cs,head,by decide,by decide⟩
  · intro mark tail _
    have hx := EvidenceString.quoted_roundtrip s (mark :: tail)
    rw [head] at hx ⊢
    change stringBody (cs ++ mark :: tail) [] = some (s,mark::tail) at hx
    rw [List.cons_append,jsonValue.eq_1]
    change (do
      let (str, left) ← stringBody (cs ++ mark :: tail) []
      return (Json.str str, left)) = _
    rw [hx]; rfl

theorem array_token (budget depth : Nat) (xs : List (String × Json)) (enough : xs.length ≤ budget)
    (valid : ∀ x ∈ xs, Token (jsonValue budget depth) x.1 x.2) :
    Token (jsonValue budget (depth+1)) (EvidenceWire.array (xs.map Prod.fst)) (.arr (xs.map Prod.snd).toArray) := by
  constructor
  · refine ⟨'[',(joined xs).toList ++ [']'],?_,by decide,by decide⟩
    simp [EvidenceWire.array,joined,String.toList_append]
  · intro mark tail _; exact array_eq _ _ _ enough valid (mark::tail)

theorem object_token (budget depth : Nat) (xs : List (String × (String × Json))) (enough : xs.length ≤ budget)
    (valid : ∀ x ∈ xs, Token (memberValue (jsonValue budget depth)) x.1 x.2) :
    Token (jsonValue budget (depth+1)) (EvidenceWire.obj (xs.map Prod.fst)) (Json.mkObj (xs.map Prod.snd)) := by
  constructor
  · refine ⟨'{',(joined xs).toList ++ ['}'],?_,by decide,by decide⟩
    simp [EvidenceWire.obj,joined,String.toList_append]
  · intro mark tail _; exact object_eq _ _ _ enough valid (mark::tail)

end NativeProof.EvidenceCollections
