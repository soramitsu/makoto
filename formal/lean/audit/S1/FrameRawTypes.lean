import FrameSlotHistory
import audit.NativeProof.RuntimeRaw

/-! All successful primitive operations retain the type inferred before
    execution, including the width of scalar and fixed-array payloads. -/

namespace NativeProof.Frames.Raw
open CoreExec RuntimeFrame RuntimeTrace RuntimeEntry TypeErasure
set_option autoImplicit false
set_option maxHeartbeats 800000

open RuntimeRvalue

theorem guarded {α : Type} {P : Prop} [Decidable P] {x : α} {f : Unit → Option α} :
    Option.bind (guard P : Option Unit) f = some x ↔ P ∧ f () = some x := by
  by_cases yes : P <;> simp [guard,yes]
  intro no; cases no


private theorem number {tag a b out : Ty} {n : Nat} {op : Bin} (source : Fits (.number tag n) a)
    (inf : binaryType op a b = some out)
    (num : op ∈ [Bin.add,.sub,.mul,.div,.mask,.shr]) (k : Nat) (small : k < 2^64) :
    Fits (.number tag k) out := by
  obtain ⟨rfl,_⟩ := source
  simp only [List.mem_cons,List.not_mem_nil,or_false] at num
  rcases num with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [binaryType,guarded] at inf <;> obtain ⟨⟨word,_⟩,rfl⟩ := inf <;>
    exact ⟨rfl,.inl ⟨word,small⟩⟩

theorem binaryFits {x y z : Value} {a b out : Ty} {op : Bin} (source : Fits x a)
    (inf : binaryType op a b = some out) (done : Binary op x y z) : Fits z out := by
  cases done with
  | eqv neg =>
    cases neg <;> simp [binaryType,guarded] at inf <;> obtain ⟨_,rfl⟩ := inf <;> exact True.intro
  | ordered op rel sel =>
    simp only [List.mem_cons,List.not_mem_nil,or_false] at sel
    rcases sel with h|h|h <;> cases h <;> simp [binaryType,guarded] at inf <;>
      obtain ⟨_,rfl⟩ := inf <;> exact True.intro
  | arithmetic op tag x y z _ _ checked =>
    apply number source inf (by cases op <;> simp [RuntimeWord.gate])
    rw [RuntimeWord.execute_exact] at checked
    split at checked
    · cases Option.some.inj checked
      omega
    · contradiction
  | divide tag x y small =>
    exact number source inf (by simp) _ (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) small)
  | shift tag x y small =>
    exact number source inf (by simp) _ (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) small)
  | mask tag x y small =>
    exact number source inf (by simp) _ (Nat.lt_of_le_of_lt Nat.and_le_left small)

variable {ts : List Ty} {s : Slots} {o : TOp} {v : Value} {t : Ty}

theorem picked (ok : Typed ts s) (inf : o.infer ts = some t)
    (hit : o.typed (read s) = some v) : Fits v t :=
  operand_fits _ _ ok.2 _ _ _ inf hit

theorem loadFits {p : Place} (ok : Typed ts s) (inf : placeType ts p = some t)
    (hit : atPlace s p = some v) : Fits v t := by
  rcases p with ⟨root,idx⟩
  cases idx with
  | none => exact ok.2 root _ _ (by simpa [atPlace] using hit) (by simpa [placeType] using inf)
  | some j =>
    cases h : ts[root]? with
    | none => simp [placeType,h] at inf
    | some tag =>
      simp [placeType,h,guarded] at inf
      obtain ⟨⟨agg,_⟩,rfl⟩ := inf
      cases r : read s root with
      | none => simp [atPlace,r] at hit
      | some x =>
        have fits := ok.2 root _ _ r h
        cases y : read s j with
        | none => simp [atPlace,r,y] at hit
        | some a =>
          cases a with
          | flag | words => simp [atPlace,r,y] at hit
          | number _ i =>
            cases x with
            | flag | number => simp [atPlace,r,y] at hit
            | words xs =>
              simp [atPlace,r,y,Option.bind_eq_some_iff] at hit
              obtain ⟨n,found,rfl⟩ := hit
              have mem := List.mem_of_getElem? found
              refine ⟨rfl,.inl ⟨rfl,?_⟩⟩
              cases tag <;> simp [aggregate] at agg
              · exact fits.2 n mem
              · exact fits n mem

private theorem readFits {n : Nat} (ok : Typed ts s) (inf : o.infer ts = some .word)
    (hit : readWord s o = some n) : n < 2^64 := by
  cases h : o.typed (read s) with
  | none => simp [readWord,h] at hit
  | some v =>
    have yes := picked ok inf h
    cases v with
    | flag | words => contradiction
    | number tag k =>
      obtain ⟨rfl,word⟩ := yes
      simp [readWord,h] at hit
      subst n
      simpa [wordType] using word

private theorem arrayFits {xs : List TOp} {ns : List Nat} (ok : Typed ts s)
    (inf : (xs.all fun x => x.infer ts == some .word) = true)
    (hit : xs.mapM (readWord s) = some ns) : Fits (.words ns) (.array xs.length) := by
  induction xs generalizing ns with
  | nil => simp at hit; simp [hit,Fits]
  | cons x xs ih =>
    simp [List.mapM_cons,Option.bind_eq_some_iff] at hit
    obtain ⟨n,head,rest,tail,rfl⟩ := hit
    simp only [List.all_cons,Bool.and_eq_true,beq_iff_eq] at inf
    obtain ⟨size,inRange⟩ := ih inf.2 tail
    simp [Fits,size,readFits ok inf.1 head]
    exact inRange

theorem evalFits {e : TExpr} (ok : Typed ts s) (inf : e.infer ts = some t)
    (hit : Eval s e v) : Fits v t := by
  cases hit with
  | use read => exact picked ok inf read
  | binary x _ operation =>
    simp only [TExpr.infer,Option.bind_eq_bind,Option.bind_eq_some_iff] at inf
    obtain ⟨_,a,_,_,out⟩ := inf
    exact binaryFits (picked ok a x) out operation
  | boolNot =>
    simp [TExpr.infer,Option.bind_eq_some_iff] at inf
    obtain ⟨_,_,_,_,rfl⟩ := inf
    exact True.intro
  | load read => exact loadFits ok inf read
  | len _ size =>
    simp [TExpr.infer,Option.bind_eq_some_iff] at inf
    obtain ⟨_,_,_,_,rfl⟩ := inf
    exact ⟨rfl,.inl ⟨rfl,size⟩⟩
  | array read =>
    simp [TExpr.infer,guarded] at inf
    obtain ⟨all,rfl⟩ := inf
    exact arrayFits ok (by simpa using all) read
  | repeated read =>
    simp [TExpr.infer,guarded] at inf
    obtain ⟨word,rfl⟩ := inf
    have small := readFits ok word read
    simp [Fits]
    intro _
    exact small

end NativeProof.Frames.Raw
