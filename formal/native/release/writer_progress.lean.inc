import WriterImage
import BulkEntries
import Utf8Complete
namespace Norito.Release.WriterProgress
open Norito.Release.Bounds Norito.Release.Acyclic

structure UtfArgs where
  first : BitVec 64
  last : BitVec 64
  size : BitVec 64
  choose : Nat → Nat → Bool
  clobber : Nat → BitVec 64
  scalar : Nat → Bool

def agrees (row : Nat × Nat × Nat) :=
  if row.2.1 = utf then row.2.2 == utfCap else BulkEntries.entries.contains row.2

theorem registered : sites.all agrees = true := by decide +kernel

theorem qualified {p d cap : Nat} (h : lookupLimit p d = some cap) :
    if d = utf then cap = utfCap else (d,cap) ∈ BulkEntries.entries := by
  unfold lookupLimit at h
  cases found : sites.find? (fun (k,q,_) => k == p && q == d) with
  | none => simp [found] at h
  | some row =>
    obtain ⟨a,b,n⟩ := row
    have which := List.find?_some found
    simp only [Bool.and_eq_true,beq_iff_eq] at which
    obtain ⟨rfl,rfl⟩ := which
    simp only [found,Option.map_some,Option.some.injEq] at h
    subst cap
    have ok := List.all_eq_true.mp registered _ (List.mem_of_find?_eq_some found)
    unfold agrees at ok
    by_cases hi : b = utf <;> simpa [hi] using ok

-- A bulk leaf carries the universal linked machine completion established at
-- this exact destination and bound. The charge is its certified upper bound.
-- A UTF leaf carries the validator's concrete return trace and entry allowance.
def callee (get : List Nat → Nat → UtfArgs) (h : List Nat) (p d n : Nat) : Prop :=
  if d = utf then
    let w := get h p
    ∃ q dt ret, Utf8Progress.entry w.first.toNat w.last.toNat w.size.toNat = some q ∧
      Utf8Progress.Run Utf8Progress.decodedTable Utf8Progress.nativeCost 84 w.choose w.clobber w.scalar q
        (Utf8Progress.entryCount w.first.toNat w.last.toNat w.size.toNat) dt ret ∧ n = 19+dt
  else BulkEntries.FinishAt d n

theorem allWritersReturn (get : List Nat → Nat → UtfArgs) (pick : List Nat → Nat → Bool) {pc cap}
    (included : (pc,cap) ∈ entries) :
    ∃ n, Returns linked pick (callee get) [] pc n ∧ n ≤ cap := by
  have info := List.all_eq_true.mp costs _ included
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at info
  have all (h : List Nat) (p d b : Nat) (found : lookupLimit p d = some b) :
      ∃ n, callee get h p d n ∧ n ≤ b := by
    have valid := qualified found
    by_cases utf8 : d = utf
    · simp only [utf8,if_true] at valid
      let w := get h p
      obtain ⟨q,dt,r,ent,done,lim⟩ := Utf8Progress.validatorTerminates _ _ _
        ⟨w.first.isLt,w.last.isLt,w.size.isLt⟩ w.choose w.clobber w.scalar
      have fits := w.last.isLt
      unfold utfCap at valid
      exact ⟨19+dt,by simpa only [callee,if_pos utf8] using
        (show ∃ q dt' ret, Utf8Progress.entry w.first.toNat w.last.toNat w.size.toNat = some q ∧
          Utf8Progress.Run Utf8Progress.decodedTable Utf8Progress.nativeCost 84 w.choose w.clobber w.scalar q
            (Utf8Progress.entryCount w.first.toNat w.last.toNat w.size.toNat) dt' ret ∧ 19+dt = 19+dt' from ⟨q,dt,r,ent,done,rfl⟩),by omega⟩
    · simp only [if_neg utf8] at valid
      exact ⟨b,by simpa only [callee,if_neg utf8] using BulkEntries.named d b valid,Nat.le_refl _⟩
  simpa only [← info.2,linked] using composed ranked pick (callee get) all [] pc (info.2 ▸ info.1)
end Norito.Release.WriterProgress
open Lean in
run_cmd do
  for a in ← collectAxioms ``Norito.Release.WriterProgress.allWritersReturn do
    unless [``propext,``Quot.sound,``Classical.choice].contains a do throwError "unexpected dependency {a}"
#print axioms Norito.Release.WriterProgress.allWritersReturn
