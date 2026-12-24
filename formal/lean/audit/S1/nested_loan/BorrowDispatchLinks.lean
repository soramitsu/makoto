import BorrowLinks
import BorrowDispatchObserved

namespace Makoto.S1.Loans.Nested.Borrow.Example

theorem dispatchLink : Verified Dispatch.raw := by
  have all := fromBytes Dispatch.received (rank := id) deepCovered
  obtain ⟨_,proj,_⟩ := Dispatch.received
  refine ⟨⟨_,proj⟩,?_⟩
  intro p seen
  obtain ⟨_,found,_,entire⟩ := all _ seen
  exact ⟨_,found,entire⟩

theorem conflictLink : Rejected Conflict.raw := rejected Conflict.received noConflict

end Makoto.S1.Loans.Nested.Borrow.Example
