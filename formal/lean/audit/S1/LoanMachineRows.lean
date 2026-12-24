import LoanMachineSite

/-! Precise array behavior across any number of nested calls. A pending
write must not change the value that a final dispatch would produce.
This is an invariant specific to the released relay and slice writer. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined
open Fixture Example
open Sequence.Demo (atIndex reheader)
open CoreVC.Native
set_option autoImplicit false
set_option maxRecDepth 65000
set_option maxHeartbeats 9000000

variable {m m' : Memory} {e : Entry.Event} {i : Nat} {xs : List Int}
  {root : Active} {keys : List Key} {x y u v : Row} {r : Value}

theorem canonical (safe : Safe (atIndex 1) Dispatch.route Dispatch.domain root keys m) :
    ∃ a b c d, m.current.frame = outerInput a b c d := by
  obtain ⟨id,f,seen,start⟩ := safe.current
  rw [show m.current.id = 8 from id] at seen
  change some Dispatch.borrower = some f at seen
  cases seen
  exact dispatchInputs (reheader (d := (atIndex 1).toWorld) start rfl)

theorem push_slot (safe : Safe (atIndex 1) Dispatch.route Dispatch.domain root keys m)
    (eff : Effect (atIndex 1) Dispatch.route (.push i xs) m m') :
    m'.current.frame 0 = m.current.frame 0 := by
  obtain ⟨x,y,u,v,shape⟩ := canonical safe
  cases eff with
  | @push j s _ _ q _ _ _ chosen _ _ _ _ =>
    subst q
    change s = outerInput x y u v at shape
    subst s
    rfl

theorem pop_slot (eff : Effect (atIndex 1) Dispatch.route (.pop e) m m') :
    ∃ x y u v, m.current.frame = outerInput x y u v ∧
      m'.current.frame 0 = some (written x y u v) := by
  cases eff with
  | @pop _ i s q f g stack a out t chosen _ target _ _ start _ final _ back =>
    subst q
    change some Dispatch.borrower = some g at target
    cases target
    obtain ⟨x,y,u,v,rfl⟩ := dispatchInputs (reheader (d := (atIndex 1).toWorld) start rfl)
    obtain ⟨_,exactOutput,got,_,_⟩ := Sequence.Demo.output x y u v
    cases final.unique rfl exactOutput
    have restoreSlot := back.completed.actions.restores
    simp only [Dispatch.route,param,restore,got,if_true,bind,Option.bind_some] at restoreSlot
    cases restoreSlot
    exact ⟨x,y,u,v,rfl,rfl⟩

def finalWrite (a : Value) :=
  (fire Sequence.plain (bindArray (fun _ => none) a)).bind (· 1)

theorem computes (x y u v : Row) :
    finalWrite (rows x y u v) = some (written x y u v) := by
  rw [finalWrite,fired _ _ _ _ _ Sequence.ordinary]
  rfl

theorem idempotent (x y u v : Row) :
    finalWrite (written x y u v) = some (written x y u v) :=
  computes x y (Dispatch.postLeft y u) (Dispatch.postRight y v)

def Stable (r : Value) (m : Memory) :=
  ∃ a, m.current.frame 0 = some a ∧ finalWrite a = some r

theorem kept {l : Machine.Label} (safe : Safe (atIndex 1) Dispatch.route Dispatch.domain root keys m)
    (eff : Effect (atIndex 1) Dispatch.route l m m') (before : Stable r m) : Stable r m' := by
  obtain ⟨a,seen,ready⟩ := before
  cases l with
  | silent => cases eff; exact ⟨_,seen,ready⟩
  | push => exact ⟨a,(push_slot safe eff).trans seen,ready⟩
  | pop =>
    obtain ⟨x,y,u,v,shape,done⟩ := pop_slot eff
    rw [shape] at seen
    change some (rows x y u v) = some a at seen
    cases seen
    cases (computes x y u v).symm.trans ready
    exact ⟨_,done,idempotent x y u v⟩

theorem stable {p : Schema.Program} {a : Machine.Config} {t : Bridge.State} {n k : Nat}
    {w : Frame} {z : Config}
    (h : Total p (atIndex 1) Dispatch.route Dispatch.domain (Dispatch.input x y u v)
      Dispatch.borrower a t n w)
    (path : Prefix p (atIndex 1) Dispatch.route (initial a (Dispatch.input x y u v)) k z) :
    Stable (written x y u v) z.memory := by
  induction path with
  | nil => exact ⟨_,rfl,computes x y u v⟩
  | snoc prev ok edge ih =>
    exact kept (h.progress _ _ prev).2.1 (h.every prev ok edge).memory ih

theorem final_dispatch {p : Schema.Program} {a : Machine.Config} {t : Bridge.State} {n : Nat}
    {w : Frame} (h : Total p (atIndex 1) Dispatch.route Dispatch.domain (Dispatch.input x y u v)
      Dispatch.borrower a t n w) :
    ∃ r, w 0 = some r ∧ ∀ s order, Sequence.Allowed order →
      fire order (bindArray s r) = some (bindArray (bindArray s r) (written x y u v)) := by
  obtain ⟨r,seen,ready⟩ := stable h h.complete
  change w 0 = some r at seen
  obtain ⟨i,j,a,b,rfl⟩ := dispatchInputs (reheader (d := (atIndex 1).toWorld) h.restored.1 rfl)
  change some (rows i j a b) = some r at seen
  cases seen
  have same := Option.some.inj ((computes i j a b).symm.trans ready)
  refine ⟨_,rfl,fun s order allowed => ?_⟩
  rw [← same]
  exact fired _ _ _ _ _ allowed

#print axioms pop_slot
#print axioms stable
#print axioms final_dispatch
end Makoto.S1.Loans.Nested.Borrow.Joint.Combined
