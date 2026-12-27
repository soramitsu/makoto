import DataGoalShape
import HostDispatch

/-! A whole byte buffer, its final referent, and the host's written
    range are distinct values. A valid window may change on error.
    An invalid window must leave the whole buffer unchanged. -/
namespace Makoto.S1.Raw.Full.HostQuestions
open Schema Goal
set_option autoImplicit false
set_option maxHeartbeats 4000000

def byteSlice : Schema.Ty := .Slice (.Int .U8)

def byteFacts (w : Term) : Term :=
  let x := Term.var (.bound 0)
  .all 0 .MathInt (.imp (.le (.int 0) x) (.imp (.lt x (.len w))
    (.range (.get (.Int .U8) w x) .U8)))

def invalidFrame (old current result : Term) : Term :=
  .and (.eq current old) (.lt result (.int 0))

def windowTerms (old current result lo hi w : Term) : List Term :=
  let inside := (Term.le (.int 0) lo).and ((lo.le hi).and (hi.le (.len old)))
  [byteFacts w,
   .imp inside (.eq (.len w) (.bin .sub hi lo)),
   .imp inside (.eq current (.splice old lo hi w)),
   .imp (.not inside) (invalidFrame old current result)]

/-- Original H3 frame as rendered by the specification reader. Check
    both slices and the full failure branch before expanding it. -/
def originalFrame (old current result lo hi : Term) : Term :=
  let inside := ((Term.le (.int 0) lo).and (lo.le hi)).and (hi.le (.len old))
  let length := (Term.len current).eq (.len old)
  let before := (Term.part current (.int 0) lo).eq (.part old (.int 0) lo)
  let after := (Term.part current hi (.len current)).eq (.part old hi (.len old))
  .and (.imp inside ((length.and before).and after))
    (.imp (.not inside) (invalidFrame old current result))

def endpoints (ts : List Term) (current : Term) : Host.Window → Option (Term × Term)
  | .all => some (.int 0,.len current)
  | .count => do return (.int 0,← ts[1]?)
  | .offset => do
    let lo ← ts[2]?
    return (lo,.bin .add lo (← ts[3]?))
  | .stat => some (.int 0,.int 64)
  | _ => none

end Makoto.S1.Raw.Full.HostQuestions
