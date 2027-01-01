import audit.NativeProof.WriterNames

/-! The certificate writer of toolchain/nativeproof, lifted from its source
to `CertificateWriterSource`, prints the canonical bytes of the independent
encoder for every typed certificate. -/
namespace NativeProof.CertificateWriter
open WriterMachine CertificateWriterSource WriterText EvidenceSource
open EvidenceReplay hiding Bytes

/-! Steps -/

private def tagged (code : Nat) : Bool :=
  decide (code = BY) || decide (code = SPLIT) || decide (code = PREMISE) || decide (code = SPECIALIZE) ||
    decide (code = WITNESS_VAR) || decide (code = EXISTS_VALUE) || decide (code = CALL) || decide (code = CONDITION)

private def argument (e : Env) (out' : Bytes) (code' a' b' : Nat) : Option Bytes :=
  if decide (code' = BY) then
    (put_translation e out' a').bind fun out' => some out'
  else if decide (code' = SPECIALIZE) then
    let pair' := [a', b']
    (put_numbers e out' pair').bind fun out' => some out'
  else if decide (code' = EXISTS_VALUE) && decide (a' ≥ 9223372036854775808) then
    (cat e out' [45]).bind fun out' =>
    (cat_number e out' (wrapSub 0 a')).bind fun out' => some out'
  else
    (cat_number e out' a').bind fun out' => some out'

private theorem put_step_eq (e : Env) (out : Bytes) (code a b : Nat) : put_step e out code a b =
    if tagged code then
      (cat e out [123]).bind fun o => (put_word e o STEPS code).bind fun o => (cat e o [58]).bind fun o =>
      (argument e o code a b).bind fun o => (cat e o [125]).bind fun o => some o
    else (put_word e out STEPS code).bind fun o => some o := rfl

private theorem step_word (s : Step) :
    put_word still [] STEPS (words s).1 = some (utf8 (EvidenceWire.quoted (stepEncoding s).1)) := by
  cases s <;> (simp only [words,stepEncoding]; decide +kernel)

private theorem plain_step {e : Env} (h : Ready e) (out : Bytes) (s : Step) (plain : tagged (words s).1 = false)
    (none : (stepEncoding s).2 = none) : put_step e out (words s).1 (words s).2.1 (words s).2.2 =
      some (out ++ utf8 (EvidenceWire.stepJSON s)) := by
  rw [put_step_eq,plain,if_neg (by decide),word_shift h,step_word s]
  simp [EvidenceWire.stepJSON,none]

private theorem tagged_step {e : Env} (h : Ready e) (out : Bytes) (s : Step) (v : String)
    (tag : tagged (words s).1 = true) (arg : ∀ o, argument e o (words s).1 (words s).2.1 (words s).2.2 = some (o ++ utf8 v))
    (json : EvidenceWire.stepJSON s = EvidenceWire.obj [EvidenceWire.member (stepEncoding s).1 v]) :
    put_step e out (words s).1 (words s).2.1 (words s).2.2 = some (out ++ utf8 (EvidenceWire.stepJSON s)) := by
  rw [put_step_eq,tag,if_pos rfl,cat_eq h,Option.bind_some,word_shift h,step_word s,Option.map_some,Option.bind_some,
    cat_eq h,Option.bind_some,arg,Option.bind_some,cat_eq h,Option.bind_some,json]
  simp [EvidenceWire.obj,EvidenceWire.member,utf8_append,show utf8 "{" = [123] by decide,
    show utf8 ":" = [58] by decide,show utf8 "}" = [125] by decide]

private theorem number_argument {e : Env} (h : Ready e) (o : Bytes) (code n : Nat) (one : code ≠ BY) (two : code ≠ SPECIALIZE)
    (three : code ≠ EXISTS_VALUE ∨ n < 9223372036854775808) (word : n < 2^64) :
    argument e o code n 0 = some (o ++ utf8 (toString n)) := by
  unfold argument
  rw [if_neg (by simpa using one),if_neg (by simpa using two),if_neg (by
    simp only [Bool.and_eq_true,decide_eq_true_eq,not_and,ge_iff_le,Nat.not_le]; intro same
    rcases three with a | b
    · exact absurd same a
    · exact b),number_eq h _ _ word]; rfl

private theorem half (n : BitVec 16) : n.toNat < 2^64 := Nat.lt_trans n.isLt (by decide)

private theorem witness {e : Env} (h : Ready e) (o : Bytes) (n : BitVec 16) :
    argument e o EXISTS_VALUE (n.toInt % 2^64).toNat 0 = some (o ++ utf8 (toString n.toInt)) := by
  have low := BitVec.le_toInt n
  have high := BitVec.toInt_lt (x := n)
  by_cases sign : 0 ≤ n.toInt
  · obtain ⟨k,eq⟩ := Int.eq_ofNat_of_zero_le sign
    have small : k < 2^15 := by rw [eq] at high; simp at high; omega
    have value : (n.toInt % 2^64).toNat = k := by rw [eq]; omega
    rw [value,eq]
    exact number_argument h o EXISTS_VALUE k (by decide) (by decide) (.inr (by omega)) (by omega)
  · obtain ⟨k,eq⟩ : ∃ k : Nat, n.toInt = Int.negSucc k := by
      cases same : n.toInt with
      | ofNat k => rw [same] at sign; exact absurd (Int.natCast_nonneg k) sign
      | negSucc k => exact ⟨k,rfl⟩
    have small : k < 2^15 := by rw [eq,Int.negSucc_eq] at low; simp at low; omega
    have value : (n.toInt % 2^64).toNat = 2^64 - (k+1) := by rw [eq,Int.negSucc_eq]; omega
    have back : wrapSub 0 (2^64 - (k+1)) = k+1 := by unfold wrapSub; omega
    rw [value]
    unfold argument
    rw [if_neg (by decide),if_neg (by decide),if_pos (by
      simp only [decide_true,Bool.true_and,decide_eq_true_eq]; omega),cat_eq h,Option.bind_some,back,
      number_eq h _ _ (by omega),Option.bind_some,eq]
    have text : toString (Int.negSucc k) = "-" ++ toString (k+1) := rfl
    rw [text,utf8_append,show utf8 "-" = [45] by decide]; simp

theorem step_eq {e : Env} (h : Ready e) (out : Bytes) (s : Step) :
    put_step e out (words s).1 (words s).2.1 (words s).2.2 = some (out ++ utf8 (EvidenceWire.stepJSON s)) := by
  cases s with
  | «by» s =>
    refine tagged_step h out (.by s) (EvidenceWire.quoted (selectorName s)) (show tagged BY = true by decide) (fun o => ?_) rfl
    unfold argument; simp only [words]; rw [if_pos (by decide),translation_eq h]; rfl
  | specialize a b =>
    refine tagged_step h out (.specialize a b) (EvidenceWire.array [toString a.toNat,toString b.toNat])
      (show tagged SPECIALIZE = true by decide) (fun o => ?_) rfl
    show argument e o SPECIALIZE a.toNat b.toNat = _
    unfold argument
    rw [if_neg (by decide),if_pos (by decide)]
    show (put_numbers e o [a.toNat,b.toNat]).bind (fun out' => some out') = _
    rw [numbers_eq h _ _ (by
      intro x m; simp only [List.mem_cons,List.not_mem_nil,or_false] at m; rcases m with rfl | rfl <;> exact half _)]; rfl
  | «exists» n => exact tagged_step h out (.exists n) (toString n.toInt) (show tagged EXISTS_VALUE = true by decide) (fun o => witness h o n) rfl
  | split n => exact tagged_step h out (.split n) (toString n.toNat) (show tagged SPLIT = true by decide) (fun o =>
      number_argument h o SPLIT _ (by decide) (by decide) (.inl (by decide)) (half n)) rfl
  | premise n => exact tagged_step h out (.premise n) (toString n.toNat) (show tagged PREMISE = true by decide) (fun o =>
      number_argument h o PREMISE _ (by decide) (by decide) (.inl (by decide)) (half n)) rfl
  | witnessVar n => exact tagged_step h out (.witnessVar n) (toString n.toNat) (show tagged WITNESS_VAR = true by decide) (fun o =>
      number_argument h o WITNESS_VAR _ (by decide) (by decide) (.inl (by decide)) (half n)) rfl
  | call n => exact tagged_step h out (.call n) (toString n.toNat) (show tagged CALL = true by decide) (fun o =>
      number_argument h o CALL _ (by decide) (by decide) (.inl (by decide)) (half n)) rfl
  | condition n => exact tagged_step h out (.condition n) (toString n.toNat) (show tagged CONDITION = true by decide) (fun o =>
      number_argument h o CONDITION _ (by decide) (by decide) (.inl (by decide)) (half n)) rfl
  | guards => exact plain_step h out .guards (by decide) rfl
  | intro => exact plain_step h out .intro (by decide) rfl
  | codec => exact plain_step h out .codec (by decide) rfl
  | refute => exact plain_step h out .refute (by decide) rfl
  | invert => exact plain_step h out .invert (by decide) rfl
  | left => exact plain_step h out .left (by decide) rfl
  | right => exact plain_step h out .right (by decide) rfl
  | contracts => exact plain_step h out .contracts (by decide) rfl
  | recurrence => exact plain_step h out .recurrence (by decide) rfl
  | records => exact plain_step h out .records (by decide) rfl

/-! The parts of the record -/

private theorem bind_then {x : Option α} {k : α → Option β} {v : α} {r : Option β} (a : x = some v) (b : k v = r) :
    x.bind k = r := by rw [a]; exact b

private def tail (xs : List String) : Bytes := xs.flatMap fun s => 44 :: utf8 s
private theorem tail_append (a b : List String) : tail (a ++ b) = tail a ++ tail b := by simp [tail]
private theorem tail_one (s : String) : tail [s] = 44 :: utf8 s := by simp [tail]
private theorem array_bytes (xs : List String) : utf8 (EvidenceWire.array xs) = [91] ++ sep (xs.map utf8) ++ [93] := by
  simp [EvidenceWire.array,commas,show utf8 "[" = [91] by decide,show utf8 "]" = [93] by decide]
private theorem member_bytes (k v : String) : utf8 (EvidenceWire.member k v) = utf8 (EvidenceWire.quoted k) ++ [58] ++ utf8 v := by
  simp [EvidenceWire.member,utf8_append,show utf8 ":" = [58] by decide]

/-- A member with a string. -/
private theorem text_member {e : Env} (h : Ready e) (out key : Bytes) (k s : String) (size : (utf8 s).length < 2^64)
    (head : key = 44 :: utf8 (EvidenceWire.quoted k) ++ [58]) {next : Bytes → Option Bytes} {r : Option Bytes}
    (rest : next (out ++ tail [EvidenceWire.member k (EvidenceWire.quoted s)]) = r) :
    ((cat e out key).bind fun o => (quoted e o (utf8 s)).bind next) = r := by
  refine bind_then (cat_eq h _ _) (bind_then (quoted_eq h _ _ size) ?_)
  rw [← rest,tail_one,member_bytes,head]; simp

private theorem parts_eq {e : Env} (h : Ready e) (out : Bytes) (xs : List Selector) {next : Bytes → Option Bytes} {r : Option Bytes}
    (rest : next (out ++ tail (EvidenceWire.optional "components" (fun s => EvidenceWire.quoted (selectorName s)) xs)) = r) :
    (if decide ((xs.map code).length > 0) then
      (cat e out [44, 34, 99, 111, 109, 112, 111, 110, 101, 110, 116, 115, 34, 58, 91]).bind fun out' =>
      (each (xs.map code).length (fun i' out' =>
          (if decide (i' > 0) then
            (cat e out' [44]).bind fun out' =>
            some out'
          else some out').bind fun out' =>
          (item (xs.map code) i').bind fun t1 =>
          (put_translation e out' t1).bind fun out' =>
          some out') out').bind fun out' =>
      (cat e out' [93]).bind fun out' =>
      some out'
    else some out).bind next = r := by
  cases xs with
  | nil => simpa [EvidenceWire.optional,tail] using rest
  | cons x xs =>
    rw [if_pos (by simp)]
    refine bind_then (bind_then (cat_eq h _ _) (listed h _ _ (fun i => utf8 (EvidenceWire.quoted (selectorName (((x::xs)[i]?).getD .direct)))) ?_ (bind_then (cat_eq h _ _) rfl))) ?_
    · intro i o hi
      congr 1; funext o
      have at_i : i < (x::xs).length := by simpa using hi
      have value : item ((x::xs).map code) i = some (code (x::xs)[i]) := by simp only [item,List.getElem?_map,List.getElem?_eq_getElem at_i,Option.map_some]
      rw [value,Option.bind_some,translation_eq h,Option.bind_some]
      show _ = some (o ++ utf8 (EvidenceWire.quoted (selectorName (((x::xs)[i]?).getD .direct))))
      rw [List.getElem?_eq_getElem at_i]; rfl
    · rw [← rest]
      congr 1
      rw [List.length_map,range_map (x::xs) (fun s => utf8 (EvidenceWire.quoted (selectorName s))) .direct]
      simp only [EvidenceWire.optional,List.isEmpty_cons,Bool.false_eq_true,if_false,tail_one,member_bytes,array_bytes,List.map_map]
      rw [show utf8 (EvidenceWire.quoted "components") = [34, 99, 111, 109, 112, 111, 110, 101, 110, 116, 115, 34] by decide +kernel]
      simp [Function.comp_def]

private theorem cuts_eq {e : Env} (h : Ready e) (out : Bytes) (xs : List (BitVec 32)) {next : Bytes → Option Bytes} {r : Option Bytes}
    (rest : next (out ++ tail (EvidenceWire.optional "cuts" (fun n : BitVec 32 => toString n.toNat) xs)) = r) :
    (if decide ((xs.map BitVec.toNat).length > 0) then
      (cat e out [44, 34, 99, 117, 116, 115, 34, 58]).bind fun out' =>
      (put_numbers e out' (xs.map BitVec.toNat)).bind fun out' =>
      some out'
    else some out).bind next = r := by
  cases xs with
  | nil => simpa [EvidenceWire.optional,tail] using rest
  | cons x xs =>
    rw [if_pos (by simp)]
    refine bind_then (bind_then (cat_eq h _ _) (bind_then (numbers_eq h _ _ ?_) rfl)) ?_
    · intro n m
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp m
      exact Nat.lt_trans b.isLt (by decide)
    · rw [← rest]
      congr 1
      simp only [EvidenceWire.optional,List.isEmpty_cons,Bool.false_eq_true,if_false,tail_one,member_bytes,List.map_map]
      rw [show utf8 (EvidenceWire.quoted "cuts") = [34, 99, 117, 116, 115, 34] by decide +kernel]
      simp [Function.comp_def]

private theorem prepared_eq {e : Env} (h : Ready e) (out : Bytes) (yes : Bool) {next : Bytes → Option Bytes} {r : Option Bytes}
    (rest : next (out ++ tail (if yes then [EvidenceWire.member "prepared" "true"] else [])) = r) :
    (if yes then
      (cat e out [44, 34, 112, 114, 101, 112, 97, 114, 101, 100, 34, 58, 116, 114, 117, 101]).bind fun out' =>
      some out'
    else some out).bind next = r := by
  cases yes with
  | false => simpa [tail] using rest
  | true =>
    rw [if_pos rfl]
    refine bind_then (bind_then (cat_eq h _ _) rfl) ?_
    rw [← rest,if_pos rfl,tail_one,show utf8 (EvidenceWire.member "prepared" "true") =
      [34, 112, 114, 101, 112, 97, 114, 101, 100, 34, 58, 116, 114, 117, 101] by decide +kernel]

private def triples (xs : List Step) : List Nat := xs.flatMap fun s => [(words s).1,(words s).2.1,(words s).2.2]
private theorem triples_length : ∀ xs, (triples xs).length = 3 * xs.length
  | [] => rfl
  | x::xs => by
    have rest := triples_length xs
    simp only [triples,List.flatMap_cons,List.length_append,List.length_cons,List.length_nil] at rest ⊢; omega
private theorem triple : ∀ (xs : List Step) (i : Nat) (hi : i < xs.length),
    item (triples xs) (3*i) = some (words xs[i]).1 ∧ item (triples xs) (3*i+1) = some (words xs[i]).2.1 ∧
      item (triples xs) (3*i+2) = some (words xs[i]).2.2
  | x::xs, 0, _ => ⟨rfl,rfl,rfl⟩
  | x::xs, i+1, hi => by
    have rest := triple xs i (by simpa using hi)
    have a : 3*(i+1) = 3*i+3 := by omega
    have b : 3*(i+1)+1 = 3*i+1+3 := by omega
    have c : 3*(i+1)+2 = 3*i+2+3 := by omega
    rw [a,show 3*i+3+1 = 3*i+1+3 by omega,show 3*i+3+2 = 3*i+2+3 by omega]
    exact rest

private theorem steps_eq {e : Env} (h : Ready e) (out : Bytes) (xs : List Step) (size : (triples xs).length < 2^64)
    {next : Bytes → Option Bytes} {r : Option Bytes}
    (rest : next (out ++ tail (EvidenceWire.optional "steps" EvidenceWire.stepJSON xs)) = r) :
    (if decide ((triples xs).length > 0) then
      (cat e out [44, 34, 115, 116, 101, 112, 115, 34, 58, 91]).bind fun out' =>
      (div (triples xs).length STEP).bind fun t2 =>
      (each t2 (fun i' out' =>
          (if decide (i' > 0) then
            (cat e out' [44]).bind fun out' =>
            some out'
          else some out').bind fun out' =>
          (mul STEP i').bind fun t3 =>
          (item (triples xs) t3).bind fun t4 =>
          (mul STEP i').bind fun t5 =>
          (add t5 1).bind fun t6 =>
          (item (triples xs) t6).bind fun t7 =>
          (mul STEP i').bind fun t8 =>
          (add t8 2).bind fun t9 =>
          (item (triples xs) t9).bind fun t10 =>
          (put_step e out' t4 t7 t10).bind fun out' =>
          some out') out').bind fun out' =>
      (cat e out' [93]).bind fun out' =>
      some out'
    else some out).bind next = r := by
  cases xs with
  | nil => simpa [EvidenceWire.optional,tail,triples] using rest
  | cons x xs =>
    have length := triples_length (x::xs)
    have count : div (triples (x::xs)).length STEP = some (x::xs).length := by
      rw [length,show STEP = 3 from rfl,div,if_neg (by decide)]; congr 1; omega
    rw [if_pos (by rw [length,List.length_cons]; simp)]
    refine bind_then (bind_then (cat_eq h _ _) (bind_then count (listed h _ _
      (fun i => utf8 (EvidenceWire.stepJSON (((x::xs)[i]?).getD .guards))) ?_ (bind_then (cat_eq h _ _) rfl)))) ?_
    · intro i o hi
      congr 1; funext o
      obtain ⟨one,two,three⟩ := triple (x::xs) i hi
      have scaled : mul STEP i = some (3*i) := by rw [show STEP = 3 from rfl,mul,if_pos (by omega)]
      have second : add (3*i) 1 = some (3*i+1) := by rw [add,if_pos (by omega)]
      have third : add (3*i) 2 = some (3*i+2) := by rw [add,if_pos (by omega)]
      simp only [scaled,second,third,one,two,three,Option.bind_some,step_eq h,List.getElem?_eq_getElem hi,Option.getD_some]
    · rw [← rest]
      congr 1
      rw [range_map (x::xs) (fun s => utf8 (EvidenceWire.stepJSON s)) .guards]
      simp only [EvidenceWire.optional,List.isEmpty_cons,Bool.false_eq_true,if_false,tail_one,member_bytes,array_bytes,List.map_map]
      rw [show utf8 (EvidenceWire.quoted "steps") = [34, 115, 116, 101, 112, 115, 34] by decide +kernel]
      simp [Function.comp_def]

/-! Rows of weights -/

private def start (rows : List Weights) (i : Nat) : Nat := ((rows.take i).map List.length).sum
private theorem start_next (rows : List Weights) (i : Nat) (hi : i < rows.length) :
    start rows (i+1) = start rows i + rows[i].length := by
  unfold start; rw [List.take_succ_eq_append_getElem hi,List.map_append,List.sum_append]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
private theorem ends_at : ∀ (rows : List Weights) (n i : Nat), i < rows.length →
    (rowEnds n rows)[i]? = some (n + start rows (i+1))
  | r::rs, n, 0, _ => by simp [rowEnds,start]
  | r::rs, n, i+1, hi => by
    have rest := ends_at rs (n+r.length) i (by simpa using hi)
    simp only [rowEnds,List.getElem?_cons_succ,rest]
    simp [start,Nat.add_assoc]
private theorem ends_length : ∀ (rows : List Weights) n, (rowEnds n rows).length = rows.length
  | [], _ => rfl
  | r::rs, n => by simp [rowEnds,ends_length rs]
private theorem row_at (rows : List Weights) (i : Nat) (hi : i < rows.length) :
    slice (rows.flatten.map BitVec.toNat) (start rows i) (start rows (i+1)) = some (rows[i].map BitVec.toNat) := by
  have split : rows.flatten = (rows.take i).flatten ++ (rows[i] ++ (rows.drop (i+1)).flatten) := by
    rw [← List.flatten_cons,← List.flatten_append,← List.drop_eq_getElem_cons hi,List.take_append_drop]
  have before : ((rows.take i).flatten.map BitVec.toNat).length = start rows i := by
    rw [List.length_map,List.length_flatten,start]
  rw [slice,split,List.map_append,List.map_append,start_next rows i hi,if_pos (by simp [← before]),← before,
    show rows[i].length = (rows[i].map BitVec.toNat).length by simp,← List.append_assoc,List.take_left' (by simp),List.drop_left]

private theorem rows_eq {e : Env} (h : Ready e) (out : Bytes) (rows : List Weights)
    {next : Bytes × Nat → Option Bytes} {r : Option Bytes}
    (rest : ∀ last, next (out ++ sep (rows.map fun row =>
      utf8 (EvidenceWire.array (row.map fun n => toString n.toNat))),last) = r) :
    (each (rowEnds 0 rows).length (fun i' (out', from') =>
      (if decide (i' > 0) then
        (cat e out' [44]).bind fun out' =>
        some out'
      else some out').bind fun out' =>
      (item (rowEnds 0 rows) i').bind fun t11 =>
      let end' := t11
      (slice (rows.flatten.map BitVec.toNat) from' end').bind fun t12 =>
      (put_numbers e out' t12).bind fun out' =>
      let from' := end'
      some (out', from')) (out,0)).bind next = r := by
  refine listed_rows h out _ (fun i => utf8 (EvidenceWire.array ((rows[i]?.getD []).map fun n => toString n.toNat))) (start rows) ?_ ?_
  · intro i o hi
    have at_i : i < rows.length := by rw [ends_length] at hi; exact hi
    dsimp only
    congr 1; funext o
    have stop : item (rowEnds 0 rows) i = some (start rows (i+1)) := by rw [item,ends_at rows 0 i at_i,Nat.zero_add]
    rw [stop,Option.bind_some,row_at rows i at_i,Option.bind_some,numbers_eq h _ _ (by
      intro n m
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp m
      exact b.isLt)]
    simp only [Option.bind_some,List.getElem?_eq_getElem at_i,Option.getD_some,List.map_map,Function.comp_def]
  · rw [ends_length,range_map rows (fun row => utf8 (EvidenceWire.array (row.map fun n => toString n.toNat))) []]
    exact rest _

/-! The whole certificate -/

/-- Every typed certificate is printed as its canonical bytes. -/
theorem encode_eq {e : Env} (h : Ready e) (c : Cert) (size : Fits (image c)) : CertificateWriterSource.encode e (image c) = some (EvidenceWire.render c) := by
  unfold CertificateWriterSource.encode
  refine bind_then (cat_eq h _ _) (bind_then (quoted_eq h _ _ size.base) ?_)
  refine parts_eq h _ c.parts ?_
  refine cuts_eq h _ c.cuts ?_
  refine text_member h _ _ "goal" _ size.goal (by decide +kernel) ?_
  refine text_member h _ _ "id" _ size.id (by decide +kernel) ?_
  refine prepared_eq h _ c.prepared ?_
  refine text_member h _ _ "profile" _ size.profile (by decide +kernel) ?_
  refine steps_eq h _ c.steps size.steps ?_
  refine bind_then (cat_eq h _ _) (bind_then (translation_eq h _ c.translation) (bind_then (cat_eq h _ _) ?_))
  refine rows_eq h _ c.weights fun last => ?_
  refine bind_then (cat_eq h _ _) ?_
  congr 1
  have hash : ∀ b, EvidenceWire.hashString b = EvidenceWire.quoted (EvidenceDigest.spelling b) := fun _ => rfl
  have whole : ∀ (x : String) (xs : List String), utf8 (EvidenceWire.obj (x::xs)) = [123] ++ utf8 x ++ tail xs ++ [125] := by
    intro x xs
    simp [EvidenceWire.obj,commas,sep,tail,List.flatMap_map,show utf8 "{" = [123] by decide,show utf8 "}" = [125] by decide]
  have order : ∀ (b g i f t w : String) (ps cs qs ss : List String),
      [b] ++ ps ++ cs ++ [g,i] ++ qs ++ [f] ++ ss ++ [t,w] = b :: (ps ++ (cs ++ ([g] ++ ([i] ++ (qs ++ ([f] ++ (ss ++ [t,w]))))))) := by
    intros; simp only [List.append_assoc,List.cons_append,List.nil_append]
  have last : tail [EvidenceWire.member "translation" (EvidenceWire.quoted (selectorName c.translation)),
      EvidenceWire.member "weights" (EvidenceWire.array (c.weights.map fun row => EvidenceWire.array (row.map fun n => toString n.toNat)))] =
      [44, 34, 116, 114, 97, 110, 115, 108, 97, 116, 105, 111, 110, 34, 58] ++ utf8 (EvidenceWire.quoted (selectorName c.translation)) ++
      [44, 34, 119, 101, 105, 103, 104, 116, 115, 34, 58, 91] ++ sep (c.weights.map fun row =>
        utf8 (EvidenceWire.array (row.map fun n => toString n.toNat))) ++ [93] := by
    simp only [tail,List.flatMap_cons,List.flatMap_nil,member_bytes,array_bytes,List.map_map,Function.comp_def]
    rw [show utf8 (EvidenceWire.quoted "translation") = [34, 116, 114, 97, 110, 115, 108, 97, 116, 105, 111, 110, 34] by decide +kernel,
      show utf8 (EvidenceWire.quoted "weights") = [34, 119, 101, 105, 103, 104, 116, 115, 34] by decide +kernel]
    simp
  rw [EvidenceWire.render,utf8_bytes,order,whole]
  simp only [tail_append]
  rw [last,member_bytes "base",show utf8 (EvidenceWire.quoted "base") = [34, 98, 97, 115, 101, 34] by decide +kernel]
  simp only [hash,List.append_assoc,List.cons_append,List.nil_append]

/-- The writer on a certificate with a canonical form. -/
theorem canonical_bytes {e : Env} (h : Ready e) (c : Cert) (size : Fits (image c)) (bytes : Bytes)
    (form : EvidenceWire.canonical c = some bytes) : CertificateWriterSource.encode e (image c) = some bytes := by
  rw [encode_eq h c size]
  simp only [EvidenceWire.canonical,bind,Option.bind_eq_some_iff] at form
  obtain ⟨_,_,_,_,same⟩ := form
  exact same

end NativeProof.CertificateWriter
