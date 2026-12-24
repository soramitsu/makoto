import BorrowSequenceGate
import BorrowSequenceDemo

/-! Vary the final destination index over all natural numbers. The first
two saves in relay are independent of that index. On the third segment,
an out-of-range destination makes the separate interpreter fail before
the assignment, even for a nonrepresentable machine literal. -/
namespace Makoto.S1.Loans.Nested.Borrow.Sequence.Demo
open Fixture Example Windows
set_option maxRecDepth 50000
set_option maxHeartbeats 9000000

def atIndex (k : Nat) := (series k).env rank

theorem validAt {k : Nat} (small : k < 6) (x y u v : Row) :
    conditions (atIndex k) 7 relaySig (relayBlock k) (middle x y u v) := by
  rw [relayBlock,conditions]
  refine ⟨middle x y u v,header (caller 2 2),rfl,rfl,rfl,?_⟩
  intro t h
  have snap : forecast (atIndex k) fanPlan (middle x y u v) = some (first x y u v) := by rfl
  cases snap.symm.trans h
  rw [conditions]
  refine ⟨second x y u v,header (caller 2 2),rfl,rfl,rfl,?_⟩
  intro q h
  have next : forecast (atIndex k) fanPlan (second x y u v) = some (restored x y u v) := by rfl
  cases next.symm.trans h
  have casesK : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases casesK with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem coveredAt {k : Nat} (small : k < 6) : Covers (atIndex k) := by
  intro i f lookup s init
  match i with
  | 5 =>
    cases lookup
    exact leaf (reheader (d := (atIndex k).toWorld) init rfl)
  | 6 =>
    cases lookup
    obtain ⟨x,y,rfl⟩ :=
      callerInputs (copy := true) (reheader (d := (atIndex k).toWorld) init rfl)
    apply cons (child := header (helper true)) <;> rfl
  | 7 =>
    cases lookup
    obtain ⟨x,y,u,v,rfl⟩ := relayInputs (sameTable (d := (atIndex k).toWorld) rfl init)
    exact validAt small x y u v
  | 8 =>
    cases lookup
    obtain ⟨x,y,u,v,rfl⟩ :=
      dispatchInputs (reheader (d := (atIndex k).toWorld) init rfl)
    let saved := setSlot (setSlot (outerInput x y u v) 1 (some (.num .usize 1))) 2
      (some (.num .usize 0))
    exact ⟨saved,relaySig,rfl,rfl,rfl,fun _ _ => rfl⟩
  | 9 => cases lookup; rfl
  | 0 | 1 | 2 | 3 | 4 | _+10 => contradiction

def probe := middle sample sample sample sample
def lateFrame := restored sample sample sample sample

theorem probeStarts (k : Nat) : Starts (atIndex k).toWorld relaySig probe := by
  refine ⟨?_,?_,?_,by simp [relaySig,header,forwarding]⟩
  · intro i ty x decl seen
    match i with
    | 0 | 1 =>
      cases decl
      cases seen
      exact (start true 2 2 sample sample).valid 0 (.Struct 1) _ rfl rfl
    | _+2 => contradiction
  · intro i mem
    simp [relaySig,header,forwarding] at mem
    rcases mem with rfl|rfl <;> exact ⟨_,rfl⟩
  · intro i miss
    match i with
    | 0 | 1 => simp [relaySig,header,forwarding] at miss
    | _+2 => rfl

theorem failsAt {k : Nat} (large : 6 ≤ k) :
    simulate (atIndex k) plain 3 7 probe = none := by
  change Regions.Core.run 7 (after k) lateFrame = none
  let place : Place := ⟨0,[.field 1,.field 0]⟩
  let value := (readView lateFrame place).getD ⟨.unit,fun _ => none⟩
  have got : readView lateFrame place = some value := by rfl
  have sequence : value.value.elems = some [byte 6,byte 1,byte 2,byte 3,byte 4,byte 5] := by rfl
  have fail : ((k : Int) < 0 ∨ (k : Int) ≥ ((0 + 1 + 1 + 1 + 1 + 1 + 1 : Nat) : Int)) := by omega
  by_cases fits : Ty.usize.Fits k
  · have read : operand lateFrame (usize k) = some (.num .usize k,lateFrame) := by
      simp [operand,usize,Value.literal,Value.num,fits]
    rw [after,Regions.Core.run]
    simp only [execute,read,need,Value.num,Bind.bind,Except.bind,show ⟨0,[.field 1,.field 0]⟩ = place from rfl,
      got,sequence,List.length_cons,List.length_nil,if_pos fail]
  · have read : operand lateFrame (usize k) = none := by
      simp [operand,usize,Value.literal,Value.num,fits]
    rw [after,Regions.Core.run]
    simp [execute,read,need,Bind.bind,Except.bind]

theorem actualBound {k : Nat} (h : AllGoals (program (atIndex k))) : k < 6 := by
  by_cases small : k < 6
  · exact small
  apply False.elim
  exact reject (i := 7) (f := relaySig) rfl (probeStarts k) (failsAt (by omega)) h

theorem exactAt (k : Nat) :
    (Accepts (atIndex k) ↔ k < 6) ∧
    (AllGoals (program (atIndex k)) ↔ k < 6) ∧
    (Entire (atIndex k) ↔ k < 6) :=
  ⟨⟨fun h => actualBound (accepted h).1,fun h => accepts_iff.mpr (coveredAt h)⟩,
    ⟨actualBound,fun h => allGoals (coveredAt h)⟩,
    ⟨fun h => actualBound h.1,fun h => entire (coveredAt h)⟩⟩

end Makoto.S1.Loans.Nested.Borrow.Sequence.Demo
