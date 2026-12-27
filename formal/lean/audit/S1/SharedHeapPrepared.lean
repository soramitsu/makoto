import SharedHeapCertified

/-! The interpreter's argument validator produces the exact initial
    store used by the decoded Shared path. -/
namespace Makoto.S1.Raw.Full.SharedHeap.Example
open Schema
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

private theorem five {xs : List LocalDecl} (size : xs.length = 5) :
    ∃ a b c d e, xs = [a,b,c,d,e] := by
  cases xs with | nil => simp at size | cons a xs =>
  cases xs with | nil => simp at size | cons b xs =>
  cases xs with | nil => simp at size | cons c xs =>
  cases xs with | nil => simp at size | cons d xs =>
  cases xs with | nil => simp at size | cons e xs =>
  cases xs with
  | nil => exact ⟨a,b,c,d,e,rfl⟩
  | cons => simp at size

theorem prepared {f : Func} (p : Schema.Program) (sig : signature f = true)
    (owner next : Nat) (stock : List Nat) (n : Int) (range : Data.inRange .I64 n = true) :
    Calls.prepare p f [boxed owner (number n .I64)] =
      some (start (boxed owner (number n .I64)) next stock).data.store := by
  simp only [signature,Bool.and_eq_true,beq_iff_eq] at sig
  obtain ⟨⟨⟨⟨⟨⟨flags,size⟩,zero⟩,one⟩,two⟩,three⟩,four⟩ := sig
  have param := flags.1.1.1.1.1
  have ps : f.params = [⟨0,.Value⟩] := by
    split at param <;> try contradiction
    assumption
  obtain ⟨a,b,c,d,e,fields⟩ := five size
  simp [typedAt,fields] at zero one two three four
  have plain : slotKinds 1 f.locals = true := slotKindsPlain (by
    simp [fields,zero.1,one.1,two.1,three.1,four.1])
  have has : fits p true 64 a.ty (boxed owner (number n .I64)) = true := by
    rw [zero.2]
    change (decide ((IntTy.I64) = .I64) && Data.inRange .I64 n) = true
    rw [range]
    rfl
  have shape : Full.typed p {f with params := [⟨0,.Value⟩]}
      ⟨[boxed owner (number n .I64),empty,empty,empty,empty],[],[]⟩ = true := by
    simp [Full.typed,fields,has,Full.fits]
  have yes : (boxed owner (number n .I64)).live = true := by
    simp [Value.live,boxed,number,Value.every,filled]
  have owned : (boxed owner (number n .I64)).owners = [owner] := by
    simp [boxed,number,Value.owners,Kind.owns]
  simp [Calls.prepare,Full.init,ps,size,plain,yes,shape,Store.inventory,Store.ids,owned,
    Value.owners,Kind.owns,guard,start]

end Makoto.S1.Raw.Full.SharedHeap.Example
