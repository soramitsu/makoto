import audit.NativeProof.WriterNumber
import audit.NativeProof.EvidenceRoundtrip

/-! The production record of a typed certificate, and what the lifted writer
prints for its strings, its lists of numbers and its names. -/
namespace NativeProof.CertificateWriter
open WriterMachine CertificateWriterSource WriterText EvidenceSource
open EvidenceReplay hiding Bytes

/-- The number of every selector in the production record. The writer finds
its name by position in a list, so a wrong number prints another name. -/
def code : Selector → Nat
  | .direct => DIRECT
  | .expanded => EXPANDED
  | .contextual => CONTEXTUAL
  | .focused => FOCUSED
  | .computed => COMPUTED
  | .sparse => SPARSE
  | .thin => THIN
  | .components => COMPONENTS
  | .cases => CASES
  | .induction => INDUCTION
  | .bounds => BOUNDS
  | .recursive => RECURSIVE
  | .recursiveCore => RECURSIVE_CORE
  | .congruence => CONGRUENCE
  | .pointwiseStore => POINTWISE_STORE
  | .relational => RELATIONAL
  | .polynomial => POLYNOMIAL
  | .abstract => ABSTRACT
  | .frames => FRAMES
  | .readChain => READ_CHAIN
  | .packedWord => PACKED_WORD
  | .frameObservations => FRAME_OBSERVATIONS
  | .guardedCalculation => GUARDED_CALCULATION
  | .rejectedCell => REJECTED_CELL
  | .callFootprint => CALL_FOOTPRINT
  | .checkedCallValue => CHECKED_CALL_VALUE
  | .frameReturn => FRAME_RETURN
  | .copyStep => COPY_STEP
  | .pruned => PRUNED
  | .grounded => GROUNDED
  | .concreteEncodings => CONCRETE_ENCODINGS
  | .wordCases => WORD_CASES
  | .caseComponents => CASE_COMPONENTS
  | .integerRelations => INTEGER_RELATIONS
  | .predicateFacts => PREDICATE_FACTS
  | .functionBounds => FUNCTION_BOUNDS
  | .boundedWords => BOUNDED_WORDS
  | .tree => TREE
  | .sliced => SLICED
  | .integerCuts => INTEGER_CUTS
  | .focusedCuts => FOCUSED_CUTS
  | .control => CONTROL
  | .finiteRange => FINITE_RANGE
  | .invertedCases => INVERTED_CASES
  | .contractCases => CONTRACT_CASES
  | .discreteCases => DISCRETE_CASES
  | .discreteRanges => DISCRETE_RANGES
  | .affine => AFFINE
  | .arithmeticClasses => ARITHMETIC_CLASSES
  | .affineClasses => AFFINE_CLASSES
  | .liftedProducts => LIFTED_PRODUCTS

/-- The three words of a step. A negative witness is stored modulo 2^64. -/
def words : Step → Nat × Nat × Nat
  | .by s => (BY,code s,0)
  | .guards => (GUARDS,0,0)
  | .intro => (INTRO,0,0)
  | .split n => (SPLIT,n.toNat,0)
  | .premise n => (PREMISE,n.toNat,0)
  | .codec => (CODEC,0,0)
  | .refute => (REFUTE,0,0)
  | .invert => (INVERT,0,0)
  | .specialize a b => (SPECIALIZE,a.toNat,b.toNat)
  | .witnessVar n => (WITNESS_VAR,n.toNat,0)
  | .exists n => (EXISTS_VALUE,(n.toInt % 2^64).toNat,0)
  | .left => (LEFT,0,0)
  | .right => (RIGHT,0,0)
  | .contracts => (CONTRACTS,0,0)
  | .call n => (CALL,n.toNat,0)
  | .condition n => (CONDITION,n.toNat,0)
  | .recurrence => (RECURRENCE,0,0)
  | .records => (RECORDS,0,0)

/-- The end of every row in the list of all weights. -/
def rowEnds : Nat → List Weights → List Nat
  | _, [] => []
  | n, r::rs => (n + r.length) :: rowEnds (n + r.length) rs

/-- The production record of a typed certificate. -/
def image (c : Cert) : Certificate where
  profile := utf8 c.profile
  base := utf8 (EvidenceDigest.spelling c.base)
  id := utf8 c.id
  goal := utf8 (EvidenceDigest.spelling c.goal)
  translation := code c.translation
  components := c.parts.map code
  cuts := c.cuts.map BitVec.toNat
  steps := c.steps.flatMap fun s => [(words s).1,(words s).2.1,(words s).2.2]
  prepared := c.prepared
  weights := c.weights.flatten.map BitVec.toNat
  ends := rowEnds 0 c.weights

/-- A vector of the production record has a length of 64 bits. -/
structure Fits (c : Certificate) : Prop where
  profile : c.profile.length < 2^64
  base : c.base.length < 2^64
  id : c.id.length < 2^64
  goal : c.goal.length < 2^64
  steps : c.steps.length < 2^64

/-! Strings -/

private theorem one_byte : ∀ n : Fin 128, (String.utf8EncodeChar (Char.ofNat n.val)).flatMap escaped =
    utf8 (EvidenceWire.escape (Char.ofNat n.val)) := by decide +kernel

private theorem high_bytes (c : Char) (h : 127 < c.toNat) : ∀ b ∈ String.utf8EncodeChar c, 128 ≤ b.toNat := by
  change 127 < c.val.toNat at h
  intro b mem
  unfold String.utf8EncodeChar at mem
  simp only [show ¬ c.val.toNat ≤ 0x7f by omega,if_false] at mem
  split at mem
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl <;> simp only [UInt8.toNat_ofNat'] <;> omega
  · split at mem
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl | rfl | rfl <;> simp only [UInt8.toNat_ofNat'] <;> omega
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      have top : c.val.toNat < 0x110000 := by
        have := c.valid; rcases this with a | a
        · have : c.val.toNat < 0xd800 := a; omega
        · exact a.2
      rcases mem with rfl | rfl | rfl | rfl <;> simp only [UInt8.toNat_ofNat'] <;> omega

private theorem flat_same (xs : Bytes) (h : ∀ b ∈ xs, 128 ≤ b.toNat) : xs.flatMap escaped = xs := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    have big := h b (by simp)
    rw [List.flatMap_cons,escaped_plain b (by omega) (by omega) (by omega),ih fun x m => h x (by simp [m])]; rfl

private theorem one_char (c : Char) : (String.utf8EncodeChar c).flatMap escaped = utf8 (EvidenceWire.escape c) := by
  by_cases low : c.toNat < 128
  · simpa using one_byte ⟨c.toNat,low⟩
  · have plain : EvidenceWire.escape c = String.singleton c := by
      unfold EvidenceWire.escape
      split <;> first | omega | simp [show ¬ c.toNat < 32 by omega]
    rw [flat_same _ (high_bytes c (by omega)),plain]; simp [utf8]

theorem quoted_eq {e : Env} (h : Ready e) (out : Bytes) (s : String) (size : (utf8 s).length < 2^64) :
    quoted e out (utf8 s) = some (out ++ utf8 (EvidenceWire.quoted s)) := by
  have all : (utf8 s).flatMap escaped = utf8 (String.join (s.toList.map EvidenceWire.escape)) := by
    rw [utf8_join,List.flatMap_map]
    simp only [utf8,List.flatMap_assoc]
    congr 1; funext c; exact one_char c
  rw [quoted_bytes h out _ size,all]
  simp [EvidenceWire.quoted,show utf8 "\"" = [34] by decide]

/-! Lists -/

def sep : List Bytes → Bytes
  | [] => []
  | x::xs => x ++ xs.flatMap fun y => 44 :: y

private theorem sep_last (xs : List Bytes) (x : Bytes) (h : xs ≠ []) : sep (xs ++ [x]) = sep xs ++ 44 :: x := by
  cases xs with
  | nil => contradiction
  | cons y ys => simp [sep]

theorem commas : ∀ xs : List String, utf8 (",".intercalate xs) = sep (xs.map utf8)
  | [] => by simp [sep,utf8]
  | [x] => by simp [sep]
  | x::y::xs => by
    have rest := commas (y::xs)
    rw [String.intercalate_cons_cons,utf8_append,utf8_append,rest]
    simp [sep,show utf8 "," = [44] by decide]

/-- A comma before every item but the first. -/
private theorem comma {e : Env} (h : Ready e) (out : Bytes) (p : Nat → Bytes) (i : Nat) :
    ∃ o, (if decide (i > 0) then (cat e (out ++ sep ((List.range i).map p)) [44]).bind fun o => some o
      else some (out ++ sep ((List.range i).map p))) = some o ∧ o ++ p i = out ++ sep ((List.range (i+1)).map p) := by
  cases i with
  | zero => exact ⟨out,by simp [sep],by simp [sep,List.range_succ]⟩
  | succ i =>
    refine ⟨out ++ sep ((List.range (i+1)).map p) ++ [44],
      by simp only [Nat.zero_lt_succ,gt_iff_lt,decide_true,if_true,cat_eq h,Option.bind_some],?_⟩
    rw [List.range_succ (n := i+1),List.map_append,List.map_singleton,sep_last _ _ (by simp)]; simp

theorem range_map (xs : List α) (f : α → Bytes) (d : α) :
    (List.range xs.length).map (fun i => f (xs[i]?.getD d)) = xs.map f := by
  apply List.ext_getElem (by simp)
  intro i a b; simp at a; simp [a]

/-- A list with a comma before every item but the first. -/
theorem listed {e : Env} (h : Ready e) {body : Nat → Bytes → Option Bytes} {next : Bytes → Option Bytes} {r : Option Bytes}
    (out : Bytes) (n : Nat) (p : Nat → Bytes)
    (round : ∀ i o, i < n → body i o =
      (if decide (i > 0) then (cat e o [44]).bind fun o => some o else some o).bind fun o => some (o ++ p i))
    (rest : next (out ++ sep ((List.range n).map p)) = r) : (each n body out).bind next = r := by
  obtain ⟨_,run,rfl⟩ := each_rule body (fun i o => o = out ++ sep ((List.range i).map p)) n out (by simp [sep]) (by
    rintro i _ hi rfl
    obtain ⟨o,first,last⟩ := comma h out p i
    exact ⟨_,by rw [round i _ hi,first]; rfl,last⟩)
  rw [run]; exact rest

/-- The same loop with a second variable that runs through `start`. -/
theorem listed_rows {e : Env} (h : Ready e) {body : Nat → Bytes × Nat → Option (Bytes × Nat)}
    {next : Bytes × Nat → Option Bytes} {r : Option Bytes} (out : Bytes) (n : Nat) (p : Nat → Bytes) (start : Nat → Nat)
    (round : ∀ i o, i < n → body i (o,start i) =
      (if decide (i > 0) then (cat e o [44]).bind fun o => some o else some o).bind fun o => some (o ++ p i,start (i+1)))
    (rest : next (out ++ sep ((List.range n).map p),start n) = r) : (each n body (out,start 0)).bind next = r := by
  obtain ⟨_,run,rfl⟩ := each_rule body (fun i s => s = (out ++ sep ((List.range i).map p),start i)) n (out,start 0)
    (by simp [sep]) (by
    rintro i _ hi rfl
    obtain ⟨o,first,last⟩ := comma h out p i
    exact ⟨_,by rw [round i _ hi,first]; rfl,by rw [last]⟩)
  rw [run]; exact rest

theorem numbers_eq {e : Env} (h : Ready e) (out : Bytes) (xs : List Nat) (word : ∀ x ∈ xs, x < 2^64) :
    put_numbers e out xs = some (out ++ utf8 (EvidenceWire.array (xs.map toString))) := by
  unfold put_numbers
  rw [cat_eq h,Option.bind_some]
  refine listed h _ _ (fun i => utf8 (toString (xs[i]?.getD 0))) ?_ ?_
  · intro i o hi
    congr 1; funext o
    have value : item xs i = some xs[i] := by simp [item,hi]
    simp only [value,Option.bind_some,number_eq h _ _ (word _ (List.getElem_mem hi)),List.getElem?_eq_getElem hi,Option.getD_some]
  · rw [cat_eq h,Option.bind_some,range_map xs (fun n => utf8 (toString n)) 0]
    simp [EvidenceWire.array,commas,show utf8 "[" = [91] by decide,show utf8 "]" = [93] by decide,Function.comp_def]

/-! Names -/

def still : Env := ⟨fun _ _ => true,0,fun _ => none,none,fun _ _ _ => none⟩
private theorem same_cat {e : Env} (h : Ready e) : cat e = cat still := by
  funext out text; rw [cat_eq h]; simp [cat,reserve,still]
private theorem still_cat (out text : Bytes) : cat still out text = some (out ++ text) := by simp [cat,reserve,still]

private def shift (o : Bytes) : Flow (Bytes × Nat × Nat) Bytes → Flow (Bytes × Nat × Nat) Bytes
  | .more (out,left,start) => .more (o ++ out,left,start)
  | .done r => .done (o ++ r)

private theorem scan_shift (body : Nat → Bytes × Nat × Nat → Option (Flow (Bytes × Nat × Nat) Bytes)) (o : Bytes)
    (one : ∀ i out left start, body i (o ++ out,left,start) = (body i (out,left,start)).map (shift o)) :
    ∀ n i out left start, scanFrom body n i (o ++ out,left,start) = (scanFrom body n i (out,left,start)).map (shift o) := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro i out left start
    simp only [scanFrom,one]
    cases body i (out,left,start) with
    | none => rfl
    | some f => cases f with
      | more s => obtain ⟨a,b,c⟩ := s; simpa [shift] using ih (i+1) a b c
      | done r => rfl

private theorem scan_moves {body : Nat → Bytes × Nat × Nat → Option (Flow (Bytes × Nat × Nat) Bytes)} {o : Bytes} {n l s : Nat}
    (one : ∀ i out left start, body i (o ++ out,left,start) = (body i (out,left,start)).map (shift o)) :
    after some (scan n body (o,l,s)) (fun (out', _, _) => some out') =
      (after some (scan n body ([],l,s)) (fun (out', _, _) => some out')).map (o ++ ·) := by
  have moved := scan_shift body o one n 0 [] l s
  rw [List.append_nil] at moved
  unfold after scan
  rw [moved]
  cases scanFrom body n 0 ([],l,s) with
  | none => rfl
  | some f => cases f with
    | more s => obtain ⟨a,b,c⟩ := s; rfl
    | done r => rfl

/-- The writer only appends. -/
theorem word_shift {e : Env} (h : Ready e) (out list : Bytes) (index : Nat) :
    put_word e out list index = (put_word still [] list index).map (out ++ ·) := by
  unfold put_word
  rw [same_cat h]
  refine scan_moves ?_
  intro i o left start
  simp only [still_cat,Option.bind_some]
  cases item8 list i with
  | none => rfl
  | some t =>
    simp only [Option.bind_some]
    split
    · rfl
    · split
      · cases slice list start i <;> simp [shift]
      · cases sub left 1 <;> cases add i 1 <;> simp [shift]

/-- The selector with a number. -/
def selectorAt : Nat → Selector
  | 0 => .direct
  | 1 => .expanded
  | 2 => .contextual
  | 3 => .focused
  | 4 => .computed
  | 5 => .sparse
  | 6 => .thin
  | 7 => .components
  | 8 => .cases
  | 9 => .induction
  | 10 => .bounds
  | 11 => .recursive
  | 12 => .recursiveCore
  | 13 => .congruence
  | 14 => .pointwiseStore
  | 15 => .relational
  | 16 => .polynomial
  | 17 => .abstract
  | 18 => .frames
  | 19 => .readChain
  | 20 => .packedWord
  | 21 => .frameObservations
  | 22 => .guardedCalculation
  | 23 => .rejectedCell
  | 24 => .callFootprint
  | 25 => .checkedCallValue
  | 26 => .frameReturn
  | 27 => .copyStep
  | 28 => .pruned
  | 29 => .grounded
  | 30 => .concreteEncodings
  | 31 => .wordCases
  | 32 => .caseComponents
  | 33 => .integerRelations
  | 34 => .predicateFacts
  | 35 => .functionBounds
  | 36 => .boundedWords
  | 37 => .tree
  | 38 => .sliced
  | 39 => .integerCuts
  | 40 => .focusedCuts
  | 41 => .control
  | 42 => .finiteRange
  | 43 => .invertedCases
  | 44 => .contractCases
  | 45 => .discreteCases
  | 46 => .discreteRanges
  | 47 => .affine
  | 48 => .arithmeticClasses
  | 49 => .affineClasses
  | _ => .liftedProducts
theorem selector_code (s : Selector) : code s < 51 ∧ selectorAt (code s) = s := by cases s <;> exact ⟨by decide,rfl⟩
theorem code_selector : ∀ n < 51, code (selectorAt n) = n := by decide

private theorem words_table : ((List.range 51).all fun n => decide
    ((if n < FIRST then put_word still [] TRANSLATIONS n else put_word still [] MORE (n - FIRST)) =
      some (utf8 (EvidenceWire.quoted (selectorName (selectorAt n)))))) = true := by decide +kernel

private theorem selector_word (s : Selector) :
    (if code s < FIRST then put_word still [] TRANSLATIONS (code s) else put_word still [] MORE (code s - FIRST)) =
      some (utf8 (EvidenceWire.quoted (selectorName s))) := by
  obtain ⟨low,same⟩ := selector_code s
  have row := of_decide_eq_true (List.all_eq_true.mp words_table (code s) (List.mem_range.mpr low))
  rwa [same] at row

theorem translation_eq {e : Env} (h : Ready e) (out : Bytes) (s : Selector) :
    put_translation e out (code s) = some (out ++ utf8 (EvidenceWire.quoted (selectorName s))) := by
  have word := selector_word s
  unfold put_translation
  by_cases low : code s < FIRST
  · rw [if_pos low] at word
    simp [low,word_shift h,word]
  · rw [if_neg low] at word
    have le : FIRST ≤ code s := by omega
    simp [low,sub,le,word_shift h,word]

end NativeProof.CertificateWriter
