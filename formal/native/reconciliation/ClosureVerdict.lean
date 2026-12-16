import ClosureImage
import ClosureAcceptance

/-!
Apply both directions to the pinned count-first closure. The modeled
observation includes the restored SP and return address and the tuple
bytes at the incoming result pointer. It excludes private stack contents.
-/
namespace NiuePay.A64.ClosureVerdict
open NiuePay.Batch ColumnMemory RecordMemory ClosureFrame ClosureMemory
open ClosureAcceptance
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {x : Regs} {m : Memory} {cols : Word} {b : Bases} {rows : List Row}

theorem accepted {slide : Word} {ret : Return}
    (p : Private x cols b (sliceLengths 1000000))
    (capture : read64 m (x 0) = some cols)
    (source : Backing m b (sliceLengths 1000000) rows)
    (ended : Returned ClosureImage.image ClosureImage.first ClosureImage.panic slide x cols b m ret) :
    (∀ r ∈ rows, r.valid) ∧
    readTuple ret.mem (x 8) = some (sumRows rows) ∧ ret.target = x 30 ∧ ret.sp = x 31 ∧
    Sums blank (sumRows rows) (fun weight => (rows.map weight).sum) ∧
    (∀ q, ¬(space x).contains q → ¬(totalsArea (x 8)).contains q → ret.mem q = m q) :=
  ClosureAcceptance.sound (image := ClosureImage.image) (first := ClosureImage.first)
    (panic := ClosureImage.panic) ClosureImage.bound p capture source ended

theorem exactlyValid (slide : Word) (p : Private x cols b (sliceLengths 1000000))
    (capture : read64 m (x 0) = some cols)
    (hdr : Header m cols b (sliceLengths 1000000))
    (source : Backing m b (sliceLengths 1000000) rows) :
    (∃ ret, Returned ClosureImage.image ClosureImage.first ClosureImage.panic slide x cols b m ret) ↔
      ∀ r ∈ rows, r.valid :=
  ClosureAcceptance.iffValid (image := ClosureImage.image) (first := ClosureImage.first)
    (panic := ClosureImage.panic) ClosureImage.bound slide p capture hdr source

/-- One wrong pair after any matching prefix suffices. No later
return, column access or tuple is needed to select the assertion. -/
theorem failedPrefix {good next : List ClosureCalls.ResultPair}
    {need actual : ClosureCalls.ResultPair}
    (plan : ClosureImage.expected = good ++ need :: next)
    (bad : actual ≠ need) (slide : Word) :
    ClosureCalls.run ClosureImage.image ClosureImage.first ClosureImage.panic
      (good ++ [actual]) = some 278 ∧
    ClosureCalls.jump ClosureImage.image ClosureImage.first slide 280 =
      some (slide + ClosureImage.panic, slide + ClosureCalls.address ClosureImage.first 281) :=
  ⟨ClosureCalls.stop ClosureImage.bound.calls plan bad [],
   (ClosureCalls.linked ClosureImage.bound.calls slide).1⟩

#print axioms accepted
#print axioms exactlyValid
#print axioms failedPrefix
end NiuePay.A64.ClosureVerdict
