import HostHeapMeasuredBranch

/-! Compose runtime measurements with the existing literal and remainder
    rules, direct calls, branches and checked loop exits. -/
namespace Makoto.S1.HostReserve.StaticBox.Lap.Nested.Measured
open Unwind (merged joined)
open Storage (Named Valid Keep)
open StaticVec (label)
open Schema Raw Full HostLive HostBox
open Across (point put path Cost)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

private def append (visit : Unwind.Scan) (a : Static.Out) (tail : Block) :
    Option Static.Out :=
  match a.next with
  | none => if tail.isEmpty then some a else none
  | some u => do
    let b ← visit u tail
    return ⟨b.next,a.exits ++ b.exits⟩

private def special (p : Schema.Program) (f : Func) (visit : Unwind.Scan) (st : Static.St)
    (x y : Stmt) : Option Static.Out :=
  match IndexGuard.recognize p f visit st x.kind y.kind with
  | some a => some a
  | none => (Residue.pair p f st x.kind y.kind).map fun u => ⟨some u,[]⟩

private def triple (p : Schema.Program) (f : Func) (visit : Unwind.Scan) (st : Static.St)
    (x y : Stmt) : Block → Option Static.Out
  | [] => none
  | z::tail => do
    let a ← recognize p f visit st x.kind y.kind z.kind
    append visit a tail

def scan (p : Schema.Program) (f : Func) (ids : List Nat) (patience : Nat) : Nat → Unwind.Scan
  | _,st,[] => some ⟨some st,[]⟩
  | 0,_,_::_ => none
  | d+1,st,x::tail =>
    let visit := scan p f ids patience d
    let next := Field.edge p f visit ids patience st x.site x.kind
    match tail with
    | [] => next.bind fun a => append visit a []
    | y::xs =>
      match triple p f visit st x y xs with
      | some a => some a
      | none =>
        match special p f visit st x y with
        | some a => append visit a xs
        | none => next.bind fun a => append visit a (y::xs)

variable {obs : Obs} {j : Job obs} {ids : List Nat} {n : Nat} {visit : Unwind.Scan}
    {st : Static.St} {xs ys : Block} {x y : Stmt} {a b : Static.Out}

private theorem stitch (sub : Borrow.Sound n j visit) (ran : Borrow.Runs n j st xs a)
    (ok : append visit a ys = some b) : Borrow.Runs n j st (xs ++ ys) b := by
  unfold append at ok
  split at ok
  · cases ys <;> cases ok
    rw [List.append_nil]
    exact ran
  rename_i u next
  obtain ⟨_,run,eq⟩ := Option.bind_eq_some_iff.mp ok
  cases eq
  exact Borrow.thenDo ran next (sub run)

private theorem specialOk (sub : Borrow.Sound n j visit)
    (ok : special j.p j.f visit st x y = some a) : Borrow.Runs n j st [x,y] a := by
  rcases x with ⟨op,site,loc⟩
  rcases y with ⟨op',site',loc'⟩
  unfold special at ok
  split at ok
  · cases ok
    exact IndexGuard.recognized sub (by assumption)
  obtain ⟨_,check,rfl⟩ := Option.map_eq_some_iff.mp ok
  exact Residue.paired check

private theorem tripleOk (sub : Borrow.Sound n j visit)
    (ok : triple j.p j.f visit st x y xs = some a) : Borrow.Runs n j st (x::y::xs) a := by
  cases xs with
  | nil => contradiction
  | cons z tail =>
    rcases x with ⟨_,_,_⟩
    rcases y with ⟨_,_,_⟩
    rcases z with ⟨_,_,_⟩
    obtain ⟨_,hit,more⟩ := Option.bind_eq_some_iff.mp ok
    exact stitch sub (recognized sub hit) more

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
      rcases head with ⟨op,site,loc⟩
      cases tail with
      | nil =>
        simp only [scan,Option.bind_eq_some_iff] at ok
        obtain ⟨_,step,more⟩ := ok
        exact stitch ih (Field.checkedEdge (loc := loc) valid ih step) more
      | cons y tail =>
        simp only [scan] at ok
        split at ok
        · cases ok
          exact tripleOk ih (by assumption)
        split at ok
        · rename_i hit
          exact stitch ih (specialOk ih hit) ok
        obtain ⟨_,step,more⟩ := Option.bind_eq_some_iff.mp ok
        exact stitch ih (Field.checkedEdge (loc := loc) valid ih step) more

def check (p : Schema.Program) (ids : List Nat) (patience depth : Nat) :=
  ids.all fun i => p.fns[i]?.any fun g =>
    Calls.declared p g && g.body.any fun code =>
      (scan p g ids patience depth (Static.begin g) code).any fun out =>
        out.next.isNone && out.exits.isEmpty

theorem issued {p : Schema.Program} {patience depth : Nat}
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
end Makoto.S1.HostReserve.StaticBox.Lap.Nested.Measured
