import LoanRecognizeInterface

/-! Recover a canonical candidate from the syntactic control structure.
A second reader will check the complete grouped code, including all
operands, so the candidate generator can ignore temporary numbers. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.Recognize
open Control Steps
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

def guess : Raw → Fragment
  | [] => .skip
  | ⟨.Call ..,_,_⟩ :: xs => .seq .dispatch (guess xs)
  | ⟨.While ..,_,_⟩ :: xs => .seq .innerLoop (guess xs)
  | ⟨.Continue _,_,_⟩ :: xs => .seq .resume (guess xs)
  | ⟨.If _ a b,_,_⟩ :: xs => .seq (.choose (guess a) (guess b)) (guess xs)
  | _ :: xs => guess xs

def join : Fragment → Fragment → Fragment
  | .skip,t => t
  | .dispatch,t => .seq .dispatch t
  | .innerLoop,t => .seq .innerLoop t
  | .resume,t => .seq .resume t
  | .seq a b,t => join a (join b t)
  | .choose a b,t => .seq (.choose (join a .skip) (join b .skip)) t

theorem recover (f : Fragment) (i : Nat) (tail : Raw) :
    guess (statements f i ++ tail) = join f (guess tail) := by
  induction f generalizing i tail with
  | skip | dispatch | innerLoop | resume => simp [statements,join,guess,call,loopStmt,probe]
  | seq a b ha hb => simp only [statements,List.append_assoc,ha,hb,join]
  | choose a b ha hb =>
    have aa (n : Nat) : guess (statements a n) = join a .skip := by
      simpa [guess] using ha n []
    have bb (n : Nat) : guess (statements b n) = join b .skip := by
      simpa [guess] using hb n []
    simp [statements,join,test,probe,guess,aa,bb]

theorem capacity (f t : Fragment) : width (join f t) = width f + width t := by
  induction f generalizing t <;> simp [join,width, *, Nat.add_assoc]

theorem budget (f t : Fragment) : depth (join f t) = depth f + depth t := by
  induction f generalizing t <;> simp [join,depth, *, Nat.add_assoc]

theorem body (f t : Fragment) (i : Nat) (k : Code) :
    lower (join f t) i k = lower f i (lower t (i+width f) k) := by
  induction f generalizing t i k <;> simp [join,lower,width,capacity, *, Nat.add_assoc]

def normal (f : Fragment) := join f .skip

theorem same_code (f : Fragment) : counter (normal f) = counter f := by
  simp only [counter,normal,body,lower]

#print axioms recover
#print axioms body
#print axioms same_code
end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.Recognize
