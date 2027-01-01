import audit.NativeProof.CertificateReaderSource
import audit.NativeProof.ReaderRules
import audit.NativeProof.CertificateWriter

/-! Every record that the lifted decoder of toolchain/nativeproof accepts is
the production record of a typed certificate. -/
namespace NativeProof.CertificateReader
open WriterMachine ReaderRules CertificateWriterSource CertificateReaderSource WriterText CertificateWriter EvidenceSource
open EvidenceReplay hiding Bytes

/-! Numbers, bytes and words -/

private theorem push_gives (e : Env) (xs : List Nat) (v : Nat) : Gives (push e xs v) (· = xs ++ [v]) := by
  unfold push
  exact Gives.skip fun _ _ => Gives.some rfl
private theorem cat_gives (e : Env) (out text : Bytes) : Gives (cat e out text) (· = out ++ text) := by
  unfold cat
  exact Gives.skip fun _ _ => Gives.some rfl
private theorem add_gives (a b : Nat) : Gives (add a b) (· = a + b) := by
  intro v run; unfold add at run; split at run
  · exact (Option.some.inj run).symm
  · cases run
private theorem item8_gives (xs : Bytes) (i : Nat) :
    Gives (item8 xs i) (fun v => ∃ hi : i < xs.length, v = xs[i].toNat) := by
  intro v run
  simp only [item8,Option.map_eq_some_iff] at run
  obtain ⟨b,at_i,rfl⟩ := run
  obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp at_i
  exact ⟨hi,rfl⟩

private def spaces (xs : Bytes) : Nat := (xs.filter fun b => b.toNat = 32).length
private theorem space_next (xs : Bytes) (i : Nat) (hi : i < xs.length) :
    spaces (xs.take (i+1)) = spaces (xs.take i) + if xs[i].toNat = 32 then 1 else 0 := by
  simp only [spaces,List.take_succ_eq_append_getElem hi,List.filter_append,List.length_append]
  by_cases h : xs[i].toNat = 32 <;> simp [h]
private theorem space_most (xs : Bytes) (i : Nat) : spaces (xs.take i) ≤ spaces xs := by
  unfold spaces; exact ((List.take_sublist i xs).filter _).length_le

/-- The position of a word is below the number of words. -/
private theorem position_gives (e : Env) (list word : Bytes) :
    Gives (position e list word) (fun n => n = UNKNOWN ∨ n < spaces list) := by
  unfold position
  refine Gives.after (Gives.scan (fun i (s : Nat × Nat) => s.1 = spaces (list.take i)) (post := fun n => n < spaces list)
    (by simp [spaces]) ?_) (fun _ _ => Gives.some (.inl rfl)) (fun _ low => Gives.some (.inr low))
  rintro i ⟨index,start⟩ hi eq
  refine Gives.bind (item8_gives list i) fun t ⟨_,at_i⟩ => ?_
  refine Gives.ite (fun other => ?_) fun space => ?_
  · refine Gives.some ?_
    have no : ¬ list[i].toNat = 32 := by simpa [at_i] using other
    show index = spaces (list.take (i+1))
    rw [space_next list i hi,if_neg no]; exact eq
  · have yes : list[i].toNat = 32 := by simpa [at_i] using space
    have more := space_next list i hi
    rw [if_pos yes] at more
    have most := space_most list (i+1)
    change index = spaces (list.take i) at eq
    refine Gives.skip fun _ _ => ?_
    refine Gives.after (inv := fun _ => True) (out := fun n => n < spaces list)
      (Gives.ite (fun _ => ?_) fun _ => Gives.some trivial) (fun _ _ => ?_) (fun r good => Gives.some good)
    · refine Gives.skip fun same _ => Gives.ite (fun _ => Gives.some ?_) fun _ => Gives.some trivial
      show index < spaces list
      omega
    · refine Gives.skip fun _ _ => Gives.bind (add_gives index 1) fun v next => Gives.some ?_
      show v = spaces (list.take (i+1))
      omega

private theorem translation_words : spaces TRANSLATIONS = 25 ∧ spaces MORE = 26 ∧ spaces STEPS = 18 := by decide +kernel

private theorem translation_gives (e : Env) (d : Document) (n : Nat) :
    Gives (translation e d n) (fun v => v = UNKNOWN ∨ ∃ s, v = code s) := by
  have known : ∀ v, v < 51 → ∃ s, v = code s := fun v low => ⟨selectorAt v,(code_selector v low).symm⟩
  unfold translation
  refine Gives.ite (fun _ => Gives.some (.inl rfl)) fun _ => ?_
  refine Gives.bind (mid := fun v => v = UNKNOWN ∨ ∃ s, v = code s) ?_ fun _ good => Gives.some good
  unfold translation_code
  refine Gives.bind (position_gives e TRANSLATIONS _) fun a first => ?_
  refine Gives.ite (fun found => Gives.some (.inr (known a ?_))) fun _ => ?_
  · have no : a ≠ UNKNOWN := of_decide_eq_true found
    rw [translation_words.1] at first
    rcases first with same | low
    · exact absurd same no
    · omega
  refine Gives.bind (position_gives e MORE _) fun b second => ?_
  refine Gives.ite (fun missing => Gives.some (.inl (of_decide_eq_true missing))) fun found => ?_
  refine Gives.bind (add_gives b FIRST) fun v sum => Gives.some (.inr (known v ?_))
  have no : ¬ b = UNKNOWN := of_decide_eq_false found
  rw [translation_words.2.1] at second
  have base : FIRST = 25 := rfl
  rcases second with same | low
  · exact absurd same no
  · omega

private theorem small_gives (e : Env) (d : Document) (n : Nat) (most : Int) :
    Gives (small e d n most) (fun v => v = UNKNOWN ∨ (v : Int) ≤ most) := by
  unfold small
  refine Gives.ite (fun _ => Gives.some (.inl rfl)) fun _ => ?_
  refine Gives.ite (fun _ => Gives.some (.inl rfl)) fun fits => ?_
  refine Gives.skip fun v run => Gives.some (.inr ?_)
  simp only [Bool.or_eq_false_iff,decide_eq_false_iff_not] at fits
  unfold toWord at run
  split at run
  · have := Option.some.inj run; omega
  · cases run

/-! Digests -/

private def hexByte (n : Nat) : UInt8 := UInt8.ofNat (if n < 10 then 48+n else 87+n)
private def Hex (b : UInt8) : Prop := ¬ b.toNat < 48 ∧ ¬ 57 < b.toNat ∨ ¬ b.toNat < 97 ∧ ¬ 102 < b.toNat
private theorem hex_digit (b : UInt8) (h : Hex b) : ∃ n : Fin 16, b = hexByte n.val := by
  unfold Hex at h
  have size := b.toNat_lt
  refine ⟨⟨if b.toNat < 58 then b.toNat-48 else b.toNat-87,by split <;> omega⟩,?_⟩
  apply UInt8.toNat_inj.mp
  simp only [hexByte,UInt8.toNat_ofNat']
  split <;> split <;> omega
private theorem hex_pair : ∀ a b : Fin 16,
    utf8 (EvidenceWire.byteHex (UInt8.ofNat (16*a.val+b.val)).toNat) = [hexByte a.val,hexByte b.val] := by decide +kernel

private theorem digits : ∀ (n : Nat) (xs : Bytes), xs.length = 2*n → (∀ b ∈ xs, Hex b) →
    ∃ bs : Bytes, bs.length = n ∧ xs = utf8 (String.join (bs.map fun b => EvidenceWire.byteHex b.toNat))
  | 0, xs, size, _ => by
    have none : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst none; exact ⟨[],rfl,by decide +kernel⟩
  | n+1, [], size, _ => by simp at size
  | n+1, [x], size, _ => by simp at size; omega
  | n+1, x::y::xs, size, all => by
    obtain ⟨a,rfl⟩ := hex_digit x (all x (by simp))
    obtain ⟨b,rfl⟩ := hex_digit y (all y (by simp))
    obtain ⟨bs,length,rest⟩ := digits n xs (by simp at size; omega) fun z m => all z (by simp [m])
    refine ⟨UInt8.ofNat (16*a.val+b.val) :: bs,by simp [length],?_⟩
    rw [List.map_cons,String.join_cons,utf8_append,hex_pair,← rest]; rfl

private def Digest (xs : Bytes) : Prop := ∃ bs : Bytes, bs.length = 32 ∧ xs = utf8 (EvidenceDigest.spelling bs)

private theorem digest_gives (e : Env) (s : Bytes) : Gives (is_digest e s) (fun yes => yes = true → Digest s) := by
  unfold is_digest
  refine Gives.bind (mid := fun bad => bad = false → s.length = 71 ∧ s.take 7 = [115, 104, 97, 50, 53, 54, 58]) ?_ fun bad head => ?_
  · refine Gives.ite (fun _ => Gives.some fun h => by cases h) fun size => ?_
    refine Gives.skip fun t run => Gives.some fun same => ?_
    have length : s.length = 71 := by simpa using of_decide_eq_false size
    simp only [slice,length] at run
    have : t = s.take 7 := by simpa using run.symm
    exact ⟨length,by simpa [this] using same⟩
  refine Gives.ite (fun _ => Gives.some fun h => by cases h) fun good => ?_
  obtain ⟨length,front⟩ := head good
  refine Gives.after (Gives.scan (fun i (_ : Unit) => ∀ j, j < i → ∀ hj : 7+j < s.length, Hex s[7+j])
    (post := fun yes => yes = true → Digest s) (by intro j h; omega) ?_) (fun _ all => Gives.some fun _ => ?_)
    (fun _ h => Gives.some h)
  · rintro i ⟨⟩ hi before
    dsimp only
    refine Gives.bind (item8_gives s (7+i)) fun a ⟨_,va⟩ => ?_
    refine Gives.bind (mid := fun x => x = false → ¬ a < 48 ∧ ¬ 57 < a) ?_ fun x first => ?_
    · refine Gives.ite (fun _ => Gives.some fun h => by cases h) fun low => ?_
      refine Gives.bind (item8_gives s (7+i)) fun b ⟨_,vb⟩ => Gives.some fun high => ?_
      exact ⟨of_decide_eq_false low,by rw [va,← vb]; exact of_decide_eq_false high⟩
    refine Gives.bind (mid := fun bad => bad = false → ∀ hj : 7+i < s.length, Hex s[7+i]) ?_ fun bad one => ?_
    · refine Gives.ite (fun _ => ?_) fun no => Gives.some fun _ _ => .inl (by rw [← va]; exact first no)
      refine Gives.bind (item8_gives s (7+i)) fun b ⟨_,vb⟩ => ?_
      refine Gives.bind (mid := fun x => x = false → ¬ b < 97 ∧ ¬ 102 < b) ?_ fun y second =>
        Gives.some fun no _ => .inr (by rw [← vb]; exact second no)
      refine Gives.ite (fun _ => Gives.some fun h => by cases h) fun low => ?_
      refine Gives.bind (item8_gives s (7+i)) fun c ⟨_,vc⟩ => Gives.some fun high => ?_
      exact ⟨of_decide_eq_false low,by rw [vb,← vc]; exact of_decide_eq_false high⟩
    · refine Gives.ite (fun _ => Gives.some fun h => by cases h) fun no => Gives.some ?_
      intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with less | rfl
      · exact before j less
      · exact one no
  · have digit : ∀ b ∈ s.drop 7, Hex b := by
      intro b m
      obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp m
      simp only [List.length_drop] at hj
      rw [List.getElem_drop]
      exact all j (by show j < 71 - 7; omega) (by omega)
    obtain ⟨bs,width,rest⟩ := digits 32 (s.drop 7) (by simp [length]) digit
    refine ⟨bs,width,?_⟩
    rw [EvidenceDigest.spelling,utf8_append,← rest,show utf8 "sha256:" = [115, 104, 97, 50, 53, 54, 58] by decide +kernel,← front,List.take_append_drop]

/-! Steps -/

private def cells (s : Step) : List Nat := [(words s).1,(words s).2.1,(words s).2.2]
private def One (out : List Nat) (r : Bool × List Nat) : Prop := r.1 = true → ∃ s, r.2 = out ++ cells s
private theorem one_no (out xs : List Nat) : Gives (some (false,xs)) (One out) := Gives.some fun h => by cases h

private theorem three {e : Env} {out : List Nat} {a b c : Nat} (s : Step) (same : [a,b,c] = cells s) :
    Gives ((push e out a).bind fun out' => (push e out' b).bind fun out' => (push e out' c).bind fun out' =>
      some (true,out')) (One out) := by
  refine Gives.bind (push_gives _ _ _) fun _ one => Gives.bind (push_gives _ _ _) fun _ two =>
    Gives.bind (push_gives _ _ _) fun _ last => Gives.some fun _ => ⟨s,?_⟩
  subst one; subst two; subst last
  rw [← same]; simp

private theorem plain_step (n : Nat) (low : n < 18)
    (other : n ≠ BY ∧ n ≠ SPLIT ∧ n ≠ PREMISE ∧ n ≠ SPECIALIZE ∧ n ≠ WITNESS_VAR ∧ n ≠ EXISTS_VALUE ∧ n ≠ CALL ∧ n ≠ CONDITION) :
    ∃ s, [n,0,0] = cells s := by
  simp only [BY,SPLIT,PREMISE,SPECIALIZE,WITNESS_VAR,EXISTS_VALUE,CALL,CONDITION] at other
  have cases : n = 1 ∨ n = 2 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 16 ∨ n = 17 := by omega
  rcases cases with h | h | h | h | h | h | h | h | h | h <;> subst h
  · exact ⟨.guards,rfl⟩
  · exact ⟨.intro,rfl⟩
  · exact ⟨.codec,rfl⟩
  · exact ⟨.refute,rfl⟩
  · exact ⟨.invert,rfl⟩
  · exact ⟨.left,rfl⟩
  · exact ⟨.right,rfl⟩
  · exact ⟨.contracts,rfl⟩
  · exact ⟨.recurrence,rfl⟩
  · exact ⟨.records,rfl⟩

private theorem half (v : Nat) (h : v = UNKNOWN ∨ (v : Int) ≤ 65535) (no : v ≠ UNKNOWN) : ∃ b : BitVec 16, v = b.toNat := by
  rcases h with same | low
  · exact absurd same no
  · exact ⟨BitVec.ofNat 16 v,by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]⟩

private theorem witness (v : Int) (low : ¬ v < -32768) (high : ¬ v > 32767) :
    ∃ b : BitVec 16, wrapWord v = (b.toInt % 2^64).toNat := by
  refine ⟨BitVec.ofInt 16 v,?_⟩
  have same : (BitVec.ofInt 16 v).toInt = v := by
    rw [BitVec.toInt_ofInt,Int.bmod_eq_of_le] <;> omega
  rw [same]; rfl

private theorem step_gives (e : Env) (d : Document) (n : Nat) (out : List Nat) : Gives (step e d n out) (One out) := by
  unfold step
  refine Gives.ite (fun _ => ?_) fun _ => ?_
  · refine Gives.bind (position_gives e STEPS _) fun c known => ?_
    refine Gives.ite (fun _ => one_no _ _) fun other => ?_
    simp only [Bool.or_eq_false_iff,decide_eq_false_iff_not] at other
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨a,b⟩,c'⟩,d'⟩,e'⟩,f⟩,g⟩,h⟩,i⟩ := other
    rw [translation_words.2.2] at known
    obtain ⟨s,same⟩ := plain_step c (by rcases known with x | x; exact absurd x a; exact x) ⟨b,c',d',e',f,g,h,i⟩
    exact three s same
  refine Gives.ite (fun _ => one_no _ _) fun _ => ?_
  refine Gives.ite (fun _ => ?_) fun _ => ?_
  · refine Gives.bind (translation_gives e d _) fun t known => ?_
    refine Gives.ite (fun _ => one_no _ _) fun found => ?_
    have no : ¬ t = UNKNOWN := of_decide_eq_false found
    rcases known with same | ⟨s,rfl⟩
    · exact absurd same no
    · exact three (.by s) rfl
  refine Gives.ite (fun _ => ?_) fun _ => ?_
  · refine Gives.ite (fun _ => one_no _ _) fun _ => ?_
    refine Gives.bind (small_gives e d _ _) fun a first => Gives.bind (small_gives e d _ _) fun b second => ?_
    refine Gives.ite (fun _ => one_no _ _) fun found => ?_
    simp only [Bool.or_eq_false_iff,decide_eq_false_iff_not] at found
    obtain ⟨x,rfl⟩ := half a first found.1
    obtain ⟨y,rfl⟩ := half b second found.2
    exact three (.specialize x y) rfl
  refine Gives.ite (fun _ => ?_) fun _ => ?_
  · refine Gives.ite (fun _ => one_no _ _) fun _ => ?_
    refine Gives.ite (fun _ => one_no _ _) fun fits => ?_
    simp only [Bool.or_eq_false_iff,decide_eq_false_iff_not] at fits
    obtain ⟨b,same⟩ := witness _ fits.1 fits.2
    exact three (.exists b) (by rw [same]; rfl)
  refine Gives.bind (mid := fun c => c = UNKNOWN ∨ ∀ v : BitVec 16, ∃ s, [c,v.toNat,0] = cells s) ?_ fun c kind => ?_
  · refine Gives.ite (fun _ => Gives.some (.inr fun v => ⟨.split v,rfl⟩)) fun _ => ?_
    refine Gives.ite (fun _ => Gives.some (.inr fun v => ⟨.premise v,rfl⟩)) fun _ => ?_
    refine Gives.ite (fun _ => Gives.some (.inr fun v => ⟨.witnessVar v,rfl⟩)) fun _ => ?_
    refine Gives.ite (fun _ => Gives.some (.inr fun v => ⟨.call v,rfl⟩)) fun _ => ?_
    exact Gives.ite (fun _ => Gives.some (.inr fun v => ⟨.condition v,rfl⟩)) fun _ => Gives.some (.inl rfl)
  refine Gives.bind (small_gives e d _ _) fun v low => ?_
  refine Gives.ite (fun _ => one_no _ _) fun found => ?_
  simp only [Bool.or_eq_false_iff,decide_eq_false_iff_not] at found
  obtain ⟨x,rfl⟩ := half v low found.2
  rcases kind with same | known
  · exact absurd same found.1
  · obtain ⟨s,same⟩ := known x
    exact three s same

/-! Members -/

private def Text (xs : Bytes) : Prop := ∃ s, xs = utf8 s
private theorem Text.append {a b : Bytes} : Text a → Text b → Text (a ++ b)
  | ⟨x,ha⟩, ⟨y,hb⟩ => ⟨x ++ y,by rw [ha,hb,utf8_append]⟩
private def Small (rows : List Weights) : Prop := ∀ row ∈ rows, ∀ w ∈ row, w.toNat < 2^63

private theorem ends_snoc : ∀ (rows : List Weights) (r : Weights) (n : Nat),
    rowEnds n (rows ++ [r]) = rowEnds n rows ++ [n + (rows.flatten.length + r.length)]
  | [], r, n => by simp [rowEnds]
  | q::rows, r, n => by
    rw [List.cons_append,rowEnds,ends_snoc rows r,rowEnds,List.flatten_cons,List.length_append]
    simp [Nat.add_assoc]

/-- What holds for the record at any time. Two members with one key could
only damage the two digests. -/
private structure Fields (c : Certificate) : Prop where
  profile : Text c.profile
  id : Text c.id
  translation : ∃ s, c.translation = code s
  components : ∃ ss : List Selector, c.components = ss.map code
  cuts : ∃ bs : List (BitVec 32), c.cuts = bs.map BitVec.toNat
  steps : ∃ ss : List Step, c.steps = ss.flatMap cells
  rows : ∃ rows : List Weights, c.weights = rows.flatten.map BitVec.toNat ∧ c.ends = rowEnds 0 rows ∧ Small rows

private def walk (d : Document) (m : Nat) : Nat → Nat
  | 0 => m
  | k+1 => d.next (walk d m k)

/-- No two members of the object at m have the same key. -/
def Distinct (d : Document) (m : Nat) : Prop := ∀ j k key, j < k → (∀ i, i ≤ k → walk d m i ≠ cert_value.NONE) →
  d.key_is (walk d m j) key = true → d.key_is (walk d m k) key = false

private def Seen (d : Document) (m k : Nat) (key : Bytes) : Prop := ∃ j, j < k ∧ d.key_is (walk d m j) key = true
private def count (b : Bool) : Nat := if b then 1 else 0
private def Once (b : Bool) (xs : Bytes) : Prop := if b then Digest xs else xs = []

private def PROFILE : Bytes := [112, 114, 111, 102, 105, 108, 101]
private def ID : Bytes := [105, 100]
private def BASE : Bytes := [98, 97, 115, 101]
private def GOAL : Bytes := [103, 111, 97, 108]
private def TRANSLATION : Bytes := [116, 114, 97, 110, 115, 108, 97, 116, 105, 111, 110]
private def WEIGHTS : Bytes := [119, 101, 105, 103, 104, 116, 115]

/-- The record after the first k members, where each flag says whether its
required member was there. -/
private structure Progress (d : Document) (m k : Nat) (c : Certificate) (found : Nat) (p i b g t w : Bool) : Prop where
  fields : Fields c
  found : found = count p + count i + count b + count g + count t + count w
  base : Once b c.base
  goal : Once g c.goal
  seen : (p = true → Seen d m k PROFILE) ∧ (i = true → Seen d m k ID) ∧ (b = true → Seen d m k BASE) ∧
    (g = true → Seen d m k GOAL) ∧ (t = true → Seen d m k TRANSLATION) ∧ (w = true → Seen d m k WEIGHTS)

private def State (d : Document) (m k : Nat) (c : Certificate) (found : Nat) : Prop := ∃ p i b g t w, Progress d m k c found p i b g t w

private theorem Seen.next {d : Document} {m k : Nat} {key : Bytes} : Seen d m k key → Seen d m (k+1) key
  | ⟨j,less,same⟩ => ⟨j,by omega,same⟩

variable {d : Document} {m k : Nat} {c : Certificate} {found : Nat}

/-- A flag of a key that the present member has is still unset. -/
private theorem unset (distinct : Distinct d m) (live : ∀ i, i ≤ k → walk d m i ≠ cert_value.NONE) {key : Bytes} {flag : Bool}
    (seen : flag = true → Seen d m k key) (now : d.key_is (walk d m k) key = true) : flag = false := by
  cases flag with
  | false => rfl
  | true =>
    obtain ⟨j,less,same⟩ := seen rfl
    rw [distinct j k key less live same] at now; cases now

private def Next (d : Document) (m k : Nat) (r : Bool × Certificate × Nat) : Prop := r.1 = true → State d m (k+1) r.2.1 r.2.2
private theorem next_no (x : Certificate × Nat) : Gives (some (false,x)) (Next d m k) := Gives.some fun h => by cases h
private theorem leave_no {inv : σ → Prop} (x : Certificate × Nat) :
    Gives (some (.done (false,x))) (Turn inv (Next d m k)) := Gives.some fun h => by cases h

/-- The optional members leave the flags as they are. -/
private theorem optional_member (h : State d m k c found) (c' : Certificate) (fields : Fields c → Fields c')
    (base : c'.base = c.base) (goal : c'.goal = c.goal) : State d m (k+1) c' found := by
  obtain ⟨p,i,b,g,t,w,f,n,hb,hg,s1,s2,s3,s4,s5,s6⟩ := h
  exact ⟨p,i,b,g,t,w,fields f,n,by rw [base]; exact hb,by rw [goal]; exact hg,
    fun x => (s1 x).next,fun x => (s2 x).next,fun x => (s3 x).next,fun x => (s4 x).next,fun x => (s5 x).next,fun x => (s6 x).next⟩

private theorem member_gives {e : Env} (texts : ∀ n, d.kind n = cert_value.STRING → Text (d.text n))
    (distinct : Distinct d m) (live : ∀ i, i ≤ k → walk d m i ≠ cert_value.NONE) (h : State d m k c found) :
    Gives (member e d (walk d m k) c found) (Next d m k) := by
  unfold member
  refine Gives.ite (fun _ => ?_) fun _ => ?_
  · refine Gives.ite (fun _ => next_no _) fun _ => Gives.some fun _ => ?_
    exact optional_member h _ (fun f => ⟨f.profile,f.id,f.translation,f.components,f.cuts,f.steps,f.rows⟩) rfl rfl
  refine Gives.ite (fun now => ?_) fun _ => ?_
  · refine Gives.bind (translation_gives e d _) fun t known => Gives.bind (add_gives found 1) fun n sum => Gives.some fun good => ?_
    have no : t ≠ UNKNOWN := of_decide_eq_true good
    obtain ⟨p,i,b,g,t',w,f,eq,hb,hg,s1,s2,s3,s4,s5,s6⟩ := h
    have fresh := unset distinct live s5 now
    subst fresh
    refine ⟨p,i,b,g,true,w,⟨f.profile,f.id,known.resolve_left no,f.components,f.cuts,f.steps,f.rows⟩,?_,hb,hg,
      fun x => (s1 x).next,fun x => (s2 x).next,fun x => (s3 x).next,fun x => (s4 x).next,fun _ => ⟨k,by omega,now⟩,fun x => (s6 x).next⟩
    show n = _
    rw [sum,eq]; simp only [count]; simp; omega
  refine Gives.ite (fun string => ?_) fun _ => ?_
  · have valid := texts _ (of_decide_eq_true string)
    refine Gives.bind (add_gives found 1) fun n sum => ?_
    refine Gives.ite (fun now => ?_) fun _ => ?_
    · refine Gives.bind (cat_gives e _ _) fun x joined => Gives.some fun _ => ?_
      obtain ⟨p,i,b,g,t,w,f,eq,hb,hg,s1,s2,s3,s4,s5,s6⟩ := h
      have fresh := unset distinct live s1 now
      subst fresh
      refine ⟨true,i,b,g,t,w,⟨by show Text x; rw [joined]; exact f.profile.append valid,f.id,f.translation,f.components,f.cuts,f.steps,f.rows⟩,?_,hb,hg,
        fun _ => ⟨k,by omega,now⟩,fun x => (s2 x).next,fun x => (s3 x).next,fun x => (s4 x).next,fun x => (s5 x).next,fun x => (s6 x).next⟩
      show n = _
      rw [sum,eq]; simp only [count]; simp; omega
    refine Gives.ite (fun now => ?_) fun _ => ?_
    · refine Gives.bind (cat_gives e _ _) fun x joined => Gives.some fun _ => ?_
      obtain ⟨p,i,b,g,t,w,f,eq,hb,hg,s1,s2,s3,s4,s5,s6⟩ := h
      have fresh := unset distinct live s2 now
      subst fresh
      refine ⟨p,true,b,g,t,w,⟨f.profile,by show Text x; rw [joined]; exact f.id.append valid,f.translation,f.components,f.cuts,f.steps,f.rows⟩,?_,hb,hg,
        fun x => (s1 x).next,fun _ => ⟨k,by omega,now⟩,fun x => (s3 x).next,fun x => (s4 x).next,fun x => (s5 x).next,fun x => (s6 x).next⟩
      show n = _
      rw [sum,eq]; simp only [count]; simp; omega
    refine Gives.ite (fun now => ?_) fun _ => ?_
    · refine Gives.bind (cat_gives e _ _) fun x joined => Gives.bind (digest_gives e _) fun yes digest => Gives.some fun good => ?_
      obtain ⟨p,i,b,g,t,w,f,eq,hb,hg,s1,s2,s3,s4,s5,s6⟩ := h
      have fresh := unset distinct live s3 now
      subst fresh
      have empty : c.base = [] := hb
      refine ⟨p,i,true,g,t,w,⟨f.profile,f.id,f.translation,f.components,f.cuts,f.steps,f.rows⟩,?_,
        by show Digest x; rw [joined,empty]; exact digest good,hg,
        fun x => (s1 x).next,fun x => (s2 x).next,fun _ => ⟨k,by omega,now⟩,fun x => (s4 x).next,fun x => (s5 x).next,fun x => (s6 x).next⟩
      show n = _
      rw [sum,eq]; simp only [count]; simp; omega
    refine Gives.ite (fun now => ?_) fun _ => next_no _
    · refine Gives.bind (cat_gives e _ _) fun x joined => Gives.bind (digest_gives e _) fun yes digest => Gives.some fun good => ?_
      obtain ⟨p,i,b,g,t,w,f,eq,hb,hg,s1,s2,s3,s4,s5,s6⟩ := h
      have fresh := unset distinct live s4 now
      subst fresh
      have empty : c.goal = [] := hg
      refine ⟨p,i,b,true,t,w,⟨f.profile,f.id,f.translation,f.components,f.cuts,f.steps,f.rows⟩,?_,hb,
        by show Digest x; rw [joined,empty]; exact digest good,
        fun x => (s1 x).next,fun x => (s2 x).next,fun x => (s3 x).next,fun _ => ⟨k,by omega,now⟩,fun x => (s5 x).next,fun x => (s6 x).next⟩
      show n = _
      rw [sum,eq]; simp only [count]; simp; omega
  refine Gives.ite (fun _ => next_no _) fun _ => ?_
  refine Gives.ite (fun _ => ?_) fun _ => ?_
  · refine Gives.after (Gives.spin (fun s : Certificate × Nat => State d m (k+1) s.1 found) (fun s => State d m (k+1) s.1 found)
      (fun _ x _ => x) ?_ e.fuel _ (optional_member h c (fun f => f) rfl rfl)) (fun s x => Gives.some fun _ => x) fun _ x => Gives.some x
    rintro ⟨c1,n1⟩ inv _
    refine Gives.bind (translation_gives e d _) fun v known => ?_
    refine Gives.ite (fun _ => leave_no _) fun found' => ?_
    have no : ¬ v = UNKNOWN := of_decide_eq_false found'
    obtain ⟨s,rfl⟩ := known.resolve_left no
    refine Gives.bind (push_gives e _ _) fun xs more => Gives.some ?_
    obtain ⟨p,i,b,g,t,w,f,eq,hb,hg,rest⟩ := inv
    obtain ⟨ss,old⟩ := f.components
    exact ⟨p,i,b,g,t,w,⟨f.profile,f.id,f.translation,⟨ss ++ [s],by show xs = _; rw [more,old]; simp⟩,f.cuts,f.steps,f.rows⟩,eq,hb,hg,rest⟩
  refine Gives.ite (fun _ => ?_) fun _ => ?_
  · refine Gives.after (Gives.spin (fun s : Certificate × Nat => State d m (k+1) s.1 found) (fun s => State d m (k+1) s.1 found)
      (fun _ x _ => x) ?_ e.fuel _ (optional_member h c (fun f => f) rfl rfl)) (fun s x => Gives.some fun _ => x) fun _ x => Gives.some x
    rintro ⟨c1,n1⟩ inv _
    refine Gives.bind (small_gives e d _ _) fun v known => ?_
    refine Gives.ite (fun _ => leave_no _) fun found' => ?_
    have no : ¬ v = UNKNOWN := of_decide_eq_false found'
    have low := known.resolve_left no
    refine Gives.bind (push_gives e _ _) fun xs more => Gives.some ?_
    obtain ⟨p,i,b,g,t,w,f,eq,hb,hg,rest⟩ := inv
    obtain ⟨bs,old⟩ := f.cuts
    refine ⟨p,i,b,g,t,w,⟨f.profile,f.id,f.translation,f.components,⟨bs ++ [BitVec.ofNat 32 v],?_⟩,f.steps,f.rows⟩,eq,hb,hg,rest⟩
    show xs = _
    rw [more,old,List.map_append,List.map_singleton,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  refine Gives.ite (fun _ => ?_) fun _ => ?_
  · refine Gives.after (Gives.spin (fun s : Certificate × Nat => State d m (k+1) s.1 found) (fun s => State d m (k+1) s.1 found)
      (fun _ x _ => x) ?_ e.fuel _ (optional_member h c (fun f => f) rfl rfl)) (fun s x => Gives.some fun _ => x) fun _ x => Gives.some x
    rintro ⟨c1,n1⟩ inv _
    refine Gives.bind (step_gives e d _ _) fun ⟨yes,xs⟩ more => ?_
    refine Gives.ite (fun _ => leave_no _) fun good => Gives.some ?_
    obtain ⟨s,new⟩ := more (by simpa using good)
    obtain ⟨p,i,b,g,t,w,f,eq,hb,hg,rest⟩ := inv
    obtain ⟨ss,old⟩ := f.steps
    refine ⟨p,i,b,g,t,w,⟨f.profile,f.id,f.translation,f.components,f.cuts,⟨ss ++ [s],?_⟩,f.rows⟩,eq,hb,hg,rest⟩
    show xs = _
    change xs = c1.steps ++ cells s at new
    rw [new,old]; simp
  refine Gives.ite (fun _ => next_no _) fun key => ?_
  have now : d.key_is (walk d m k) WEIGHTS = true := by simpa using key
  refine Gives.bind (add_gives found 1) fun n sum => ?_
  have ready : State d m (k+1) c n := by
    obtain ⟨p,i,b,g,t,w,f,eq,hb,hg,s1,s2,s3,s4,s5,s6⟩ := h
    have fresh := unset distinct live s6 now
    subst fresh
    refine ⟨p,i,b,g,t,true,f,?_,hb,hg,fun x => (s1 x).next,fun x => (s2 x).next,fun x => (s3 x).next,fun x => (s4 x).next,
      fun x => (s5 x).next,fun _ => ⟨k,by omega,now⟩⟩
    rw [sum,eq]; simp only [count]; simp
  refine Gives.after (Gives.spin (fun s : Certificate × Nat => State d m (k+1) s.1 n) (fun s => State d m (k+1) s.1 n)
    (fun _ x _ => x) ?_ e.fuel _ ready) (fun s x => Gives.some fun _ => x) fun _ x => Gives.some x
  rintro ⟨c1,n1⟩ inv _
  refine Gives.ite (fun _ => leave_no _) fun _ => ?_
  obtain ⟨p,i,b,g,t,w,f,eq,hb,hg,rest⟩ := inv
  obtain ⟨rows,old,ends,small⟩ := f.rows
  -- Within a row the record has the weights of the row and not yet its end.
  let Row (s : Certificate × Nat) : Prop := ∃ row : Weights, s.1 = { c1 with weights := (rows.flatten ++ row).map BitVec.toNat } ∧
    ∀ w ∈ row, w.toNat < 2^63
  refine Gives.after (Gives.spin Row Row (fun _ x _ => x) ?_ e.fuel (c1,d.first n1) ⟨[],by simp [← old],by simp⟩) ?_ fun _ x => Gives.some x
  · rintro ⟨c2,n2⟩ ⟨row,same,low⟩ _
    refine Gives.bind (small_gives e d _ _) fun v known => ?_
    refine Gives.ite (fun _ => leave_no _) fun found' => ?_
    have no : ¬ v = UNKNOWN := of_decide_eq_false found'
    have bound := known.resolve_left no
    refine Gives.bind (push_gives e _ _) fun xs more => Gives.some ⟨row ++ [BitVec.ofNat 64 v],?_,?_⟩
    · change c2 = _ at same
      subst same
      show ({ c1 with weights := xs } : Certificate) = _
      rw [more,← List.append_assoc,List.map_append (l₂ := [_]),List.map_singleton,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    · intro w mem
      rcases List.mem_append.mp mem with a | a
      · exact low w a
      · rw [List.mem_singleton.mp a,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]; omega
  · rintro ⟨c2,n2⟩ ⟨row,same,low⟩
    change c2 = _ at same
    subst same
    refine Gives.bind (push_gives e _ _) fun xs more => Gives.some ?_
    refine ⟨p,i,b,g,t,w,⟨f.profile,f.id,f.translation,f.components,f.cuts,f.steps,rows ++ [row],?_,?_,?_⟩,eq,hb,hg,rest⟩
    · simp
    · show xs = _
      rw [more]
      show c1.ends ++ [((rows.flatten ++ row).map BitVec.toNat).length] = _
      rw [ends,ends_snoc]; simp [Function.comp_def]
    · intro r mem
      rcases List.mem_append.mp mem with a | a
      · exact small r a
      · rw [List.mem_singleton.mp a]; exact low

/-! The whole record -/

/-- Two properties of `cert_json::parse` for a text in valid UTF-8 whose
parse succeeds. They come from reading its source and are hypotheses here,
not theorems.

* `texts`, valid UTF-8 strings: the text of every string node is the UTF-8
  form of a string.
* `keys`, distinct object keys: no two members of the root object have the
  same key.

`certificate_writer.sh` tests both on `np_cert::decode` alone, with texts
that break them and with changed copies of the parser. -/
structure Parsed (e : Env) : Prop where
  texts : ∀ bytes d problem root d' problem', e.utf8_problem bytes = some [] → e.parse bytes d problem = some (root,d',problem') →
    root ≠ cert_value.NONE → ∀ n, d'.kind n = cert_value.STRING → ∃ s : String, d'.text n = utf8 s
  keys : ∀ bytes d problem root d' problem', e.utf8_problem bytes = some [] → e.parse bytes d problem = some (root,d',problem') →
    root ≠ cert_value.NONE → d'.kind root = cert_value.TABLE → Distinct d' (d'.first root)

/-- Every record that the decoder accepts is the record of a typed
certificate, and no weight of it needs the sign bit. -/
theorem decoded {e : Env} (parsed : Parsed e) {bytes : Bytes} {empty c : Certificate} (start : blank e = some empty)
    (run : CertificateReaderSource.decode e bytes empty = some (true,c)) :
    ∃ t : Cert, c = image t ∧ t.base.length = 32 ∧ t.goal.length = 32 ∧ ∀ row ∈ t.weights, ∀ w ∈ row, w.toNat < 2^63 := by
  have fresh : empty = ({ profile := [], base := [], id := [], goal := [], translation := DIRECT, components := [], cuts := [], steps := [], prepared := false, weights := [], ends := [] } : Certificate) :=
    (Option.some.inj start).symm
  let Good (r : Bool × Certificate) : Prop := r.1 = true → ∃ t : Cert, r.2 = image t ∧ t.base.length = 32 ∧ t.goal.length = 32 ∧ Small t.weights
  have no : ∀ x, Gives (some (false,x)) Good := fun _ => Gives.some fun h => by cases h
  refine (?_ : Gives (CertificateReaderSource.decode e bytes empty) Good) _ run rfl
  unfold CertificateReaderSource.decode
  refine Gives.ite (fun _ => no _) fun _ => ?_
  refine Gives.skip fun bad valid => ?_
  refine Gives.ite (fun _ => no _) fun fine => ?_
  have none : bad = [] := by simpa using fine
  subst none
  refine Gives.skip fun d0 _ => Gives.skip fun ⟨root,d,problem⟩ read => ?_
  refine Gives.ite (fun _ => no _) fun table => ?_
  simp only [Bool.or_eq_false_iff,decide_eq_false_iff_not,Decidable.not_not] at table
  have texts := parsed.texts _ _ _ _ _ _ valid read table.1
  have distinct := parsed.keys _ _ _ _ _ _ valid read table.1 table.2
  let Inv (s : Certificate × Nat × Nat) : Prop := ∃ k, s.2.2 = walk d (d.first root) k ∧
    (∀ i, i < k → walk d (d.first root) i ≠ cert_value.NONE) ∧ State d (d.first root) k s.1 s.2.1
  refine Gives.after (out := Good) (Gives.spin Inv Inv (fun _ x _ => x) ?_ e.fuel _ ⟨0,rfl,by intro i h; omega,?_⟩) ?_ fun _ x => Gives.some x
  · rintro ⟨c1,found,m⟩ ⟨k,at_m,before,state⟩ more
    change m = _ at at_m
    have here : m ≠ cert_value.NONE := of_decide_eq_true (Option.some.inj more)
    subst at_m
    have live : ∀ i, i ≤ k → walk d (d.first root) i ≠ cert_value.NONE := by
      intro i le
      rcases Nat.lt_or_eq_of_le le with a | rfl
      · exact before i a
      · exact here
    refine Gives.bind (member_gives texts distinct live state) fun ⟨yes,c2,n2⟩ next => ?_
    refine Gives.ite (fun _ => Gives.some fun h => by cases h) fun good => Gives.some ?_
    exact ⟨k+1,rfl,fun i less => live i (by omega),next (by simpa using good)⟩
  · refine ⟨false,false,false,false,false,false,⟨⟨"",?_⟩,⟨"",?_⟩,⟨.direct,?_⟩,⟨[],?_⟩,⟨[],?_⟩,⟨[],?_⟩,[],?_,?_,?_⟩,rfl,?_,?_,
      by simp,by simp,by simp,by simp,by simp,by simp⟩
    all_goals subst fresh
    all_goals first | rfl | (intro r m; cases m)
  · rintro ⟨c1,found,m⟩ ⟨k,_,_,p,i,b,g,t,w,f,eq,hb,hg,_⟩
    refine Gives.some fun six => ?_
    have total : found = 6 := of_decide_eq_true six
    change found = _ at eq
    have both : b = true ∧ g = true := by
      rw [total] at eq
      cases p <;> cases i <;> cases b <;> cases g <;> cases t <;> cases w <;> simp [count] at eq ⊢
    obtain ⟨rfl,rfl⟩ := both
    obtain ⟨base,baseWidth,hbase⟩ : Digest c1.base := hb
    obtain ⟨goal,goalWidth,hgoal⟩ : Digest c1.goal := hg
    obtain ⟨profile,hprofile⟩ := f.profile
    obtain ⟨id,hid⟩ := f.id
    obtain ⟨translation,htranslation⟩ := f.translation
    obtain ⟨parts,hparts⟩ := f.components
    obtain ⟨cuts,hcuts⟩ := f.cuts
    obtain ⟨steps,hsteps⟩ := f.steps
    obtain ⟨rows,hweights,hends,small⟩ := f.rows
    refine ⟨{
      profile := profile, base := base, id := id, goal := goal, translation := translation, parts := parts, cuts := cuts,
      steps := steps, weights := rows, prepared := c1.prepared },?_,baseWidth,goalWidth,small⟩
    cases c1
    simp only at hbase hgoal hprofile hid htranslation hparts hcuts hsteps hweights hends
    subst hbase hgoal hprofile hid htranslation hparts hcuts hsteps hweights hends
    rfl

/-- The record of an accepted certificate is printed as the bytes that it was
read from only if they are the canonical form of a typed certificate. The
independent reader reads the same certificate from them.

`parsed` is the assumption about `cert_json::parse`: its strings are valid
UTF-8 (`Parsed.texts`) and its object keys are distinct (`Parsed.keys`). The
theorem does not prove these two properties. Nor does it say that the decoder
accepts every canonical text. -/
theorem accepted {e : Env} (ready : Ready e) (parsed : Parsed e) {bytes : Bytes} {empty c : Certificate}
    (start : blank e = some empty) (run : CertificateReaderSource.decode e bytes empty = some (true,c)) (size : Fits c)
    (again : CertificateWriterSource.encode e c = some bytes) :
    ∃ t : Cert, c = image t ∧ EvidenceWire.canonical t = some bytes ∧ EvidenceRead.read bytes = some t := by
  obtain ⟨t,rfl,base,goal,small⟩ := decoded parsed start run
  have same : EvidenceWire.render t = bytes := Option.some.inj ((encode_eq ready t size).symm.trans again)
  have short : bytes.length ≤ EvidenceSource.byteLimit := by
    unfold CertificateReaderSource.decode at run
    by_cases long : decide (bytes.length > MAX_BYTES) = true
    · rw [if_pos long] at run; cases run
    · have : ¬ bytes.length > 1048576 := by simpa [MAX_BYTES] using long
      show bytes.length ≤ 2^20; omega
  have form : EvidenceWire.canonical t = some bytes := by
    have weights : (t.weights.all fun row => row.all fun w => w.toNat < 2^63) = true := by
      simp only [List.all_eq_true,decide_eq_true_eq]; exact small
    simp [EvidenceWire.canonical,guard,weights,same,short]
  exact ⟨t,rfl,form,EvidenceRoundtrip.read_canonical t bytes base goal form⟩

end NativeProof.CertificateReader
