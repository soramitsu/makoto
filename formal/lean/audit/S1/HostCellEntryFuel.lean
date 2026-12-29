import HostCellEntryStock

/-! Bound the search using the initial Core rank. Once any amount
    of fuel reaches the constructor, a shorter run either reaches it
    with fewer unused names or yields the ordinary resource limit. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {obs : Machine.Obs} {b : Raw.Budget}
    {a : HostBox.Request obs} {o : Heap.Oracle} {q : Node obs} {n k : Nat}
    {c : Raw.Config Raw.Window} {s : HostBox.Memory obs} {bs : List UInt8} {t : Store}

open HostReserve.VC.Bound (grow extend effectMore threshold)
variable {extra : List Nat} {m : Nat}

def refuel (a : HostBox.Request obs) (n : Nat) := {a with fuel := n}

def additional (a : HostBox.Request obs) (f : Func) (t : Store) (n m : Nat) :=
  let state := Calls.boot f a.fid t a.budget a.input
  List.range' ((HostBox.visible state).foldr Nat.max 0 + 1 + n) (m-n)

theorem stocked (more : n ≤ m) :
    HostBox.start (refuel a m) f t =
      grow (HostBox.start (refuel a n) f t) (additional a f t n m) := by
  simp only [HostBox.start,HostBox.initial,refuel,grow,additional,List.range'_append_1,
    Nat.add_sub_of_le more]

def Boot (p : Schema.Program) (a : HostBox.Request obs) (f : Func)
    (c : Raw.Config Raw.Window) (t : Store) :=
  0 < a.budget.depth ∧ p.fns[a.fid]? = some f ∧
    Raw.beginAt Raw.machine p a.fid = some c ∧ Calls.prepare p f a.args = some t

theorem compared (ready : Boot p a f c t) (more : n ≤ m) :
    enter p (refuel a m) = (enter p (refuel a n)).map (supply (additional a f t n m)) ∨
    (n < threshold a.budget ∧ enter p (refuel a n) = none ∧
      ∃ i ticks, HostReserve.enter p (refuel a n) = .rejected .limit i ticks) := by
  obtain ⟨depth,fn,start,frame⟩ := ready
  have rank : Raw.rank a.budget c + 1 = threshold a.budget :=
    HostReserve.VC.Bound.initialRank (p := p)
      (a := ⟨a.fid,a.args,a.budget,a.fuel,a.next,a.world,a.input⟩) start
  have stock : n ≤ (HostBox.start (refuel a n) f t).stock.length := by
    simp [HostBox.start,HostBox.initial,refuel]
  have here (k : Nat) : enter p (refuel a k) =
      seek p f a.budget a.oracle k c (HostBox.start (refuel a k) f t) := by
    simp [enter,refuel,depth,fn,start,frame,guard]
  rw [here,here,stocked more]
  rcases search (f := f) (p := p) (c := c) (b := a.budget) (o := a.oracle)
      (extra := additional a f t n m) stock more with same|⟨_,low,miss,site,ticks,ran⟩
  · exact .inl same
  · refine .inr ⟨by omega,miss,site,ticks,?_⟩
    simp only [HostReserve.enter,refuel,Nat.ne_of_gt depth,ite_false,fn,start,frame]
    exact ran

theorem growEntry (h : Opening p (refuel a n) q f c t) :
    Boot p a f c t ∧ ∀ m, n ≤ m →
      enter p (refuel a m) = some (supply (additional a f t n m) q) := by
  have ready : Boot p a f c t := ⟨h.depth,h.function,h.initial,h.prepared⟩
  refine ⟨ready,?_⟩
  intro m more
  have ok := open_iff.mpr ⟨_,_,_,h⟩
  rcases compared ready more with same|⟨_,miss,_⟩
  · rw [same,ok]; rfl
  · rw [ok] at miss; contradiction

#print axioms stocked
#print axioms compared
#print axioms growEntry

end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry
