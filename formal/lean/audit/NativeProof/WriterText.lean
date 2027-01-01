import audit.NativeProof.CertificateWriterSource
import audit.NativeProof.EvidenceWire

/-! The writer's strings and numbers are the UTF-8 bytes of the independent
spelling, for every string and every number below 2^64. -/
namespace NativeProof.WriterText
open WriterMachine CertificateWriterSource

/-- Every reservation succeeds and a loop may test its condition 21 times, once
more than the largest word has digits. -/
structure Ready (e : Env) : Prop where
  grow : ∀ out n, e.grow out n = true
  fuel : 21 ≤ e.fuel

def utf8 (s : String) : Bytes := s.toList.flatMap String.utf8EncodeChar

private theorem array_bytes (bs : ByteArray) : bs.toList = bs.data.toList := by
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

theorem utf8_bytes (s : String) : s.toUTF8.toList = utf8 s := by
  rw [array_bytes,String.toUTF8_eq_toByteArray,← String.utf8Encode_toList]
  simp [List.utf8Encode,utf8]

@[simp] theorem utf8_append (a b : String) : utf8 (a ++ b) = utf8 a ++ utf8 b := by
  simp [utf8]

theorem utf8_join (xs : List String) : utf8 (String.join xs) = xs.flatMap utf8 := by
  simp only [utf8,String.toList_join,List.flatMap_assoc]; rfl

theorem cat_eq {e : Env} (h : Ready e) (out text : Bytes) : cat e out text = some (out ++ text) := by
  simp [cat,reserve,h.grow]

/-- The rule of a loop that always runs to its end. -/
theorem each_rule (body : Nat → σ → Option σ) (inv : Nat → σ → Prop) (n : Nat) (s : σ)
    (start : inv 0 s) (step : ∀ i s, i < n → inv i s → ∃ t, body i s = some t ∧ inv (i+1) t) :
    ∃ t, each n body s = some t ∧ inv n t := by
  have go : ∀ k i s, i + k = n → inv i s → ∃ t, eachFrom body k i s = some t ∧ inv n t := by
    intro k
    induction k with
    | zero => intro i s e h; exact ⟨s,rfl,by simpa [← e] using h⟩
    | succ k ih =>
      intro i s e h
      obtain ⟨t,run,good⟩ := step i s (by omega) h
      obtain ⟨u,rest,last⟩ := ih (i+1) t (by omega) good
      exact ⟨u,by simp [eachFrom,run,rest],last⟩
  exact go n 0 s (by omega) start

/-- The same rule with the statements after the loop. -/
theorem each_then {body : Nat → σ → Option σ} {k : σ → Option ρ} {n : Nat} {s : σ} {r : ρ} (inv : Nat → σ → Prop)
    (start : inv 0 s) (step : ∀ i s, i < n → inv i s → ∃ t, body i s = some t ∧ inv (i+1) t)
    (rest : ∀ t, inv n t → k t = some r) : (each n body s).bind k = some r := by
  obtain ⟨t,run,good⟩ := each_rule body inv n s start step
  simpa [run] using rest t good

/-- The bytes that the writer prints for one byte of a string. -/
def escaped (b : UInt8) : Bytes :=
  if b.toNat = 34 then [92,34] else if b.toNat = 92 then [92,92] else if b.toNat = 8 then [92,98]
  else if b.toNat = 9 then [92,116] else if b.toNat = 10 then [92,110] else if b.toNat = 12 then [92,102]
  else if b.toNat = 13 then [92,114] else if b.toNat < 32 then utf8 ("\\u00" ++ EvidenceWire.byteHex b.toNat) else [b]

theorem escaped_plain (b : UInt8) (low : 32 ≤ b.toNat) (q : b.toNat ≠ 34) (s : b.toNat ≠ 92) : escaped b = [b] := by
  unfold escaped
  repeat rw [if_neg (by omega)]

private def digits : Bytes := [48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 97, 98, 99, 100, 101, 102]
private def hexOf (n : Nat) : Bool := match item8 digits (n >>> 4), item8 digits (n &&& 15) with
  | some x, some y => [92,117,48,48,byte x,byte y] == utf8 ("\\u00" ++ EvidenceWire.byteHex n)
  | _, _ => false

private theorem hex_eq (n : Nat) (h : n < 32) : ∃ x y, item8 digits (n >>> 4) = some x ∧ item8 digits (n &&& 15) = some y ∧
    [92,117,48,48,byte x,byte y] = utf8 ("\\u00" ++ EvidenceWire.byteHex n) := by
  have all : ∀ n : Fin 32, hexOf n.val = true := by decide +kernel
  have one := all ⟨n,h⟩
  unfold hexOf at one
  split at one
  next x y a b => exact ⟨x,y,a,b,by simpa using one⟩
  next => contradiction

theorem quoted_bytes {e : Env} (h : Ready e) (out text : Bytes) (size : text.length < 2^64) :
    quoted e out text = some (out ++ [34] ++ text.flatMap escaped ++ [34]) := by
  let inv : Nat → Bytes × Nat → Prop := fun i s =>
    s.2 ≤ i ∧ s.1 ++ (text.take i).drop s.2 = out ++ [34] ++ (text.take i).flatMap escaped
  unfold quoted
  rw [cat_eq h]
  simp only [Option.bind_some]
  refine each_then inv (by simp [inv]) ?_ ?_
  · intro i s hi ⟨le,eq⟩
    obtain ⟨o,f⟩ := s
    have value : item8 text i = some (text[i]).toNat := by simp [item8,hi]
    have grown : text.take (i+1) = text.take i ++ [text[i]] := by simp
    have len : (text.take i).length = i := by simp; omega
    simp only [value,Option.bind_some]
    by_cases plain : 32 ≤ (text[i]).toNat ∧ (text[i]).toNat ≠ 34 ∧ (text[i]).toNat ≠ 92
    · refine ⟨(o,f),by simp [plain],by simp only; omega,?_⟩
      simp only at le eq ⊢
      rw [grown,List.drop_append_of_le_length (by omega),List.flatMap_append,← List.append_assoc,eq]
      simp [escaped_plain _ plain.1 plain.2.1 plain.2.2]
    · have cut : slice text f i = some ((text.take i).drop f) := by simp [slice]; omega
      have up : add i 1 = some (i+1) := by simp [add]; omega
      have chain : ∀ x : Bytes, (o ++ (text.take i).drop f) ++ x = out ++ [34] ++ (text.take i).flatMap escaped ++ x := by
        intro x; rw [eq]
      have nothing : (text.take (i+1)).drop (i+1) = [] := by simp
      refine ⟨(o ++ (text.take i).drop f ++ escaped text[i],i+1),?_,by simp,by
        simp only [nothing]; rw [chain,grown]
        simp only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc]⟩
      rw [if_neg (by simpa using plain)]
      simp only [cut,up,cat_eq h,Option.bind_some,decide_eq_true_eq]
      unfold escaped
      repeat (split; · rfl)
      have small : (text[i]).toNat < 32 := by omega
      obtain ⟨x,y,hx,hy,eqn⟩ := hex_eq _ small
      simp only [digits] at hx hy
      simp only [hx,hy,Option.bind_some,if_pos small,← eqn,List.append_assoc,List.cons_append,List.nil_append]
  · intro ⟨last,start⟩ ⟨bound,final⟩
    have cut : slice text start text.length = some ((text.take text.length).drop start) := by simp [slice]; omega
    simp only [Option.bind_some,cut,cat_eq h]
    simp only at final
    rw [final]; simp

end NativeProof.WriterText
