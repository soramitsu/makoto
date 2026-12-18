import LocalCCandidateOutput

/-!
No two different tuples of decimal fields give the same complete lookup
line. This includes row, tick, index, addresses, lengths, capacity and
the contents sampled before comparison. A zero byte is a decimal token,
not a terminator. The proof uses the actual formatting function.
-/
namespace NativeProof.LocalCCandidate
open LocalCFrame (Memory Byte)
open LocalCTransferLog (Clock)
open LocalCPrint (output)
open LocalCGuardLog (lead)
open LocalCDecision (data)

def numbers (xs : List Nat) := xs.flatMap (fun x => output (single x))

private def decimal (x : Nat) := (Nat.toDigits 10 x).map Char.toNat

private theorem formatNat (x : Nat) : output (single x) = 32 :: decimal x := by
  change 32 :: (x.repr.toList.map Char.toNat ++ []) = _
  rw [Nat.toList_repr,List.append_nil]
  rfl

private theorem spaces (x : Nat) (xs : List Nat) :
    (decimal x ++ numbers xs).takeWhile (· != 32) = decimal x := by
  have good : ∀ d ∈ decimal x, (d != 32) = true := by
    intro d hd
    obtain ⟨c,accepted,rfl⟩ := List.mem_map.mp hd
    have lo := (Char.isDigit_iff_toNat.mp
      (Nat.isDigit_of_mem_toDigits (by decide) (by decide) accepted)).1
    change 48 ≤ c.toNat at lo
    simp only [bne_iff_ne]
    omega
  rw [List.takeWhile_append_of_pos good]
  cases xs <;> simp [numbers,formatNat]

private theorem uniqueDecimal {x y : Nat} (eq : decimal x = decimal y) : x = y := by
  have same : Nat.toDigits 10 x = Nat.toDigits 10 y :=
    (List.map_inj_right (f := Char.toNat) fun _ _ => Char.toNat_inj.mp).mp eq
  have got := congrArg (fun cs => Nat.ofDigitChars 10 cs 0) same
  simpa only [Nat.ofDigitChars_ten_toDigits] using got

private theorem cons (x : Nat) (xs : List Nat) :
    numbers (x :: xs) = 32 :: (decimal x ++ numbers xs) := by
  simp [numbers,formatNat]

theorem uniqueNumbers {xs ys : List Nat} (eq : numbers xs = numbers ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      rw [cons] at eq
      contradiction
  | cons x xs ih =>
    cases ys with
    | nil =>
      rw [cons] at eq
      contradiction
    | cons y ys =>
      rw [cons,cons] at eq
      have full := (List.cons.inj eq).2
      have same := congrArg (List.takeWhile (· != 32)) full
      rw [spaces,spaces] at same
      cases uniqueDecimal same
      rw [ih (List.append_cancel_left full)]

private theorem body (bs : List Byte) : bodyText bs = numbers (bs.map Fin.val) := by
  simp [bodyText,numbers,List.flatMap_map]

def values (w : Fields) := [w.ptr,w.len,w.cap]

private theorem descriptor (addr : Nat) (w : Fields) :
    output (fields addr w) = numbers (addr :: values w) := by
  simp [numbers,fields,values,single,output,LocalCPrint.chunk]

private theorem header (c : Clock) (tag : Int) :
    output (lead c tag) = (tag % 256).toNat :: numbers [c.row,c.tick] := by
  simp [numbers,lead,single,output,LocalCPrint.chunk]

private theorem joined (xs ys : List Nat) :
    numbers xs ++ numbers ys = numbers (xs ++ ys) := by
  simp [numbers]

private theorem kLine (m : Memory) (c : Clock) (i a : Nat) :
    candidateLine m c i a =
      75 :: (numbers (c.row :: c.tick :: i :: a :: (values (metadata m a) ++
        (data m a).map Fin.val)) ++ [10]) := by
  have one : output (single i) = numbers [i] := by simp [numbers]
  simp only [candidateLine,body,descriptor,header,one,List.cons_append,joined]
  rfl

private theorem qLine (m : Memory) (c : Clock) (a : Nat) :
    queryLine m c a = 81 :: (numbers (c.row :: c.tick :: a :: values (metadata m a)) ++ [10]) := by
  simp only [queryLine,descriptor,header,List.cons_append,joined]
  rfl

private theorem sameFields {x y : Fields} (ptr : x.ptr = y.ptr) (len : x.len = y.len)
    (cap : x.cap = y.cap) : x = y := by
  cases x; cases y
  simp only [Fields.mk.injEq]
  exact ⟨ptr,len,cap⟩

theorem uniqueCandidate {m u : Memory} {c d : Clock} {i j a b : Nat}
    (same : candidateLine m c i a = candidateLine u d j b) :
    c.row = d.row ∧ c.tick = d.tick ∧ i = j ∧ a = b ∧
    metadata m a = metadata u b ∧ data m a = data u b := by
  rw [kLine,kLine] at same
  have eq := uniqueNumbers (List.append_cancel_right (List.cons.inj same).2)
  simp only [values,List.cons_append,List.nil_append,List.cons.injEq] at eq
  obtain ⟨row,tick,idx,addr,ptr,len,cap,bytes⟩ := eq
  refine ⟨row,tick,idx,addr,?_,(List.map_inj_right (fun _ _ => Fin.ext)).mp bytes⟩
  exact sameFields ptr len cap

theorem uniqueQuery {m u : Memory} {c d : Clock} {a b : Nat}
    (same : queryLine m c a = queryLine u d b) :
    c.row = d.row ∧ c.tick = d.tick ∧ a = b ∧ metadata m a = metadata u b := by
  rw [qLine,qLine] at same
  have eq := uniqueNumbers (List.append_cancel_right (List.cons.inj same).2)
  simp only [values,List.cons.injEq,and_true] at eq
  obtain ⟨row,tick,addr,ptr,len,cap⟩ := eq
  exact ⟨row,tick,addr,sameFields ptr len cap⟩

run_cmd do
  checkNativeProofAxioms ``uniqueNumbers
  checkNativeProofAxioms ``uniqueCandidate
  checkNativeProofAxioms ``uniqueQuery

end NativeProof.LocalCCandidate
