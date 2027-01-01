import HostHeapApartBranch

/-! Partition a decoded block into a checked prefix and its exact tail.
    The two-statement recognizer can be nested inside either a measured
    runtime guard or a literal guard. -/
namespace Makoto.S1.HostReserve.StaticBox.Lap.Nested.Apart
open Unwind (merged joined)
open Storage (Named Valid Keep)
open StaticVec (label)
open Schema Raw Full HostLive HostBox
open Across (point put path Cost)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

private def pair (p : Schema.Program) (f : Func) (ids : List Nat) (visit : Unwind.Scan)
    (st : Static.St) (x y : Stmt) : Option Static.Out :=
  match recognize p f ids visit st x.kind y.kind with
  | some a => some a
  | none =>
    match IndexGuard.recognize p f visit st x.kind y.kind with
    | some a => some a
    | none => (Residue.pair p f st x.kind y.kind).map fun u => ⟨some u,[]⟩

def first (p : Schema.Program) (f : Func) (ids : List Nat) (visit : Unwind.Scan)
    (st : Static.St) (x : Stmt) : Block → Option (Static.Out × Block)
  | [] => none
  | y::ys =>
    match pair p f ids visit st x y with
    | some a => some (a,ys)
    | none =>
      match ys with
      | [] => none
      | z::zs => (Measured.recognize p f visit st x.kind y.kind z.kind).map (·,zs)

variable {obs : Obs} {j : Job obs} {st : Static.St} {visit : Unwind.Scan}
    {x y : Stmt} {xs ys : Block} {a : Static.Out} {n : Nat} {ids : List Nat}

private theorem paired (calls : Borrow.Issued obs j.p ids n)
    (sub : Borrow.Sound (n+1) j visit) (ok : pair j.p j.f ids visit st x y = some a) :
    Borrow.Runs (n+1) j st [x,y] a := by
  rcases x with ⟨_,_,_⟩
  rcases y with ⟨_,_,_⟩
  unfold pair at ok
  split at ok
  · cases ok
    exact recognized calls sub (by assumption)
  split at ok
  · cases ok
    exact IndexGuard.recognized sub (by assumption)
  obtain ⟨_,hit,rfl⟩ := Option.map_eq_some_iff.mp ok
  exact Residue.paired hit

theorem splitFirst (calls : Borrow.Issued obs j.p ids n)
    (sub : Borrow.Sound (n+1) j visit)
    (ok : first j.p j.f ids visit st x xs = some (a,ys)) :
    ∃ front : Block, x::xs = front ++ ys ∧ Borrow.Runs (n+1) j st front a := by
  cases xs with
  | nil => contradiction
  | cons y tail =>
    simp only [first] at ok
    split at ok
    · cases ok
      exact ⟨[x,y],rfl,paired calls sub (by assumption)⟩
    cases tail with
    | nil => contradiction
    | cons z zs =>
      obtain ⟨_,hit,eq⟩ := Option.map_eq_some_iff.mp ok
      cases eq
      rcases x with ⟨_,_,_⟩
      rcases y with ⟨_,_,_⟩
      rcases z with ⟨_,_,_⟩
      exact ⟨[_,_,_],rfl,Measured.recognized sub hit⟩

#print axioms splitFirst
end Makoto.S1.HostReserve.StaticBox.Lap.Nested.Apart
