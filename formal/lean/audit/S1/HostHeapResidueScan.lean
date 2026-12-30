import HostHeapResiduePair

/-! The same pair can occur in nested branches, loop tests and
    bodies and throughout recursive call groups. Each subblock
    inherits the loan-aware edge and jump rules. -/
namespace Makoto.S1.HostReserve.StaticBox.Lap.Nested.Residue
open Storage (Named Valid Keep)
open StaticVec (label)
open Schema Raw Full HostLive HostBox
open Across (point put path Cost)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

private def single (p : Schema.Program) (f : Func) (ids : List Nat)
    (patience : Nat) (visit : Unwind.Scan) (st : Static.St) (x : Stmt)
    (tail : Block) : Option Static.Out := do
  let a ← Field.edge p f visit ids patience st x.site x.kind
  match a.next with
  | none => if tail.isEmpty then some a else none
  | some u =>
    let b ← visit u tail
    return ⟨b.next,a.exits ++ b.exits⟩

def scan (p : Schema.Program) (f : Func) (ids : List Nat) (patience : Nat) : Nat → Unwind.Scan
  | _,st,[] => some ⟨some st,[]⟩
  | 0,_,_::_ => none
  | d+1,st,x::tail =>
    let visit := scan p f ids patience d
    match tail with
    | [] => single p f ids patience visit st x []
    | y::xs =>
      match pair p f st x.kind y.kind with
      | some u => visit u xs
      | none => single p f ids patience visit st x (y::xs)

variable {obs : Obs} {j : Job obs} {ids : List Nat} {n patience : Nat}
    {st : Static.St} {visit : Unwind.Scan} {xs : Block} {x : Stmt} {a : Static.Out}

private theorem singleOk (valid : Borrow.Issued obs j.p ids n) (sub : Borrow.Sound (n+1) j visit)
    (ok : single j.p j.f ids patience visit st x xs = some a) :
    Borrow.Runs (n+1) j st (x::xs) a := by
  rcases x with ⟨op,site,loc⟩
  simp only [single,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨_,pass,more⟩ := ok
  split at more
  · cases xs <;> cases more
    exact Field.checkedEdge (loc := loc) valid sub pass
  rename_i u next
  obtain ⟨_,run,eq⟩ := Option.bind_eq_some_iff.mp more
  cases eq
  exact Borrow.thenDo (Field.checkedEdge (loc := loc) valid sub pass) next (sub run)

theorem scanned (j : Job obs) (valid : Borrow.Issued obs j.p ids n) (patience d : Nat) :
    Borrow.Sound (n+1) j (scan j.p j.f ids patience d) := by
  induction d with
  | zero =>
    intro st code a ok
    cases code <;> cases ok
    exact Borrow.empty
  | succ d ih =>
    intro st code a ok
    cases code with
    | nil => cases ok; exact Borrow.empty
    | cons head tail =>
      cases tail with
      | nil => exact singleOk valid ih (patience := patience) ok
      | cons second rest =>
        rcases head with ⟨op,site,loc⟩
        rcases second with ⟨op',site',loc'⟩
        simp only [scan] at ok
        split at ok
        · rename_i check
          exact Borrow.thenDo (paired (a := site) (b := site') (loc := loc) (span := loc')
            check) rfl (ih ok)
        exact singleOk valid ih ok

def check (p : Schema.Program) (ids : List Nat) (patience depth : Nat) :=
  ids.all fun i => p.fns[i]?.any fun g =>
    Calls.declared p g && g.body.any fun code =>
      (scan p g ids patience depth (Static.begin g) code).any fun out =>
        out.next.isNone && out.exits.isEmpty

theorem issued {p : Schema.Program} {depth : Nat}
    (obs : Obs) (ok : check p ids patience depth = true) (n : Nat) :
    Borrow.Issued obs p ids n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro i g mem index
    have proof := List.all_eq_true.mp ok i mem
    simp only [index,Option.any_some,Bool.and_eq_true,Option.any_eq_true,
      Option.isNone_iff_eq_none,List.isEmpty_iff] at proof
    obtain ⟨decl,code,body,⟨_,_⟩,accepted,noTail,noJump⟩ := proof
    cases noTail
    cases noJump
    refine ⟨decl,code,body,?_⟩
    intro child program owner
    subst p g
    cases n with
    | zero => exact Borrow.exhausted
    | succ d => exact scanned child (ih d (by omega)) patience depth accepted

#print axioms scanned
#print axioms issued
end Makoto.S1.HostReserve.StaticBox.Lap.Nested.Residue
