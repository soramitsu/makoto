import LoanTraceSound
import LoanControlDerive

/-! The tag of a loop step records its scalar argument, its live
destination slot while suspended and the result subsequently written.
A direct dispatch contributes a distinct final tag. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Traced
open Fixture (Row)
open Sequence.Demo (atIndex)
open CoreVC.Native.Example.CheckedMixed
set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 12000000

abbrev Tag := Option (Option Value × Option Value × Option Value)

def tag (r : Record) : Tag :=
  r.outer.map fun b => (b 2,b 5,r.resumed 5)

def liveResult (i k : Nat) : Option Value :=
  if i = 0 then none else some (.num .u8 k)

def stamps (n : Nat) : Nat → List Tag
  | 0 => []
  | i+1 =>
    some (some (.num .u8 (n-i : Nat)),liveResult i (n-i),some (.num .u8 (n-i-1 : Nat))) ::
      stamps n i

theorem stamp_length (n i : Nat) : (stamps n i).length = i := by
  induction i with
  | zero => rfl
  | succ _ ih => simp [stamps,ih]

variable {s : Frame} {i k : Nat} {x y u v : Row}

theorem phase (live : Loop.Live s k i (rows x y u v)) (log : List Record)
    (c : Structured.Choice) :
    block merged c.val Loop.code.head ⟨s,log⟩ =
      some ⟨Loop.head s (decide (0 < k)),log⟩ := by
  simp [block,Loop.code,List.foldlM,perform,Loop.applyOp,live.2.1,Loop.head,Value.num]

theorem iterate (live : Loop.Live s (k+1) i (rows x y u v))
    (bound : k+1+i ≤ 255) (log : List Record) (c : Structured.Choice) :
    ∃ r, tag r = some (some (.num .u8 (k+1 : Nat)),s 5,some (.num .u8 k)) ∧
      block merged c.val Loop.code.body ⟨s,log⟩ =
        some ⟨Loop.advanced s k (i+1) (written x y u v),r::log⟩ := by
  obtain ⟨r,_,saved,updated,exec⟩ := stepped Structured.original live.1 live.2.1 (by omega)
  have result : r.resumed =
      setSlot (bindArray s (written x y u v)) 5 (some (.num .u8 k)) := by
    simpa using updated
  refine ⟨r,?_,?_⟩
  · have stored : suspend s 2 = some (.num .u8 (k+1 : Nat)) := live.2.1
    simp [tag,saved,stored,result,setSlot]
    rfl
  have fit : 0 ≤ (i : Int) ∧ (i : Int) < 65535 := by omega
  simp [block,Loop.code,List.foldlM,perform,(exec _ c.property).1,save,
    Loop.advanced,Loop.applyOp,result,bindArray,setSlot,live.2.2,fit,Value.num,guard]

theorem finish (live : Loop.Live s 0 i (rows x y u v)) (log : List Record)
    (c : Structured.Choice) :
    ∃ r, tag r = none ∧ block merged c.val Loop.code.tail ⟨s,log⟩ =
      some ⟨bindArray s (written x y u v),r::log⟩ := by
  obtain ⟨r,_,empty,result,ran⟩ := exited Structured.original live.1
  exact ⟨r,by simp [tag,empty],by
    simp [block,Loop.code,List.foldlM,perform,(ran _ c.property).1,save,result]⟩

end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Traced
