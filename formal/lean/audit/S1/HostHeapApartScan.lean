import HostHeapApartHead

/-! A finite scan of each body, including both arms, suffices at any
    execution fuel. Re-enter each callee with one less unit of fuel. -/
namespace Makoto.S1.HostReserve.StaticBox.Lap.Nested.Apart
open Unwind (merged joined)
open Storage (Named Valid Keep)
open StaticVec (label)
open Schema Raw Full HostLive HostBox
open Across (point put path Cost)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def front (p : Schema.Program) (f : Func) (ids : List Nat) (patience : Nat)
    (visit : Unwind.Scan) (st : Static.St) (x : Stmt) (xs : Block) : Option (Static.Out × Block) :=
  match first p f ids visit st x xs with
  | some part => some part
  | none => (Field.edge p f visit ids patience st x.site x.kind).map (·,xs)

def scan (p : Schema.Program) (f : Func) (ids : List Nat) (patience : Nat) : Nat → Unwind.Scan
  | _,st,[] => some ⟨some st,[]⟩
  | 0,_,_::_ => none
  | d+1,st,x::xs => do
    let visit := scan p f ids patience d
    let (a,ys) ← front p f ids patience visit st x xs
    match a.next with
    | none => if ys.isEmpty then some a else none
    | some u =>
      let b ← visit u ys
      return ⟨b.next,a.exits ++ b.exits⟩

variable {obs : Obs} {j : Job obs} {st : Static.St} {visit : Unwind.Scan}
    {x : Stmt} {xs ys : Block} {a : Static.Out} {n patience : Nat} {ids : List Nat}

theorem prefixOf (calls : Borrow.Issued obs j.p ids n)
    (sub : Borrow.Sound (n+1) j visit)
    (ok : front j.p j.f ids patience visit st x xs = some (a,ys)) :
    ∃ code : Block, x::xs = code ++ ys ∧ Borrow.Runs (n+1) j st code a := by
  unfold front at ok
  split at ok
  · cases ok
    exact splitFirst calls sub (by assumption)
  obtain ⟨_,hit,eq⟩ := Option.map_eq_some_iff.mp ok
  cases eq
  rcases x with ⟨_,_,loc⟩
  exact ⟨[_],rfl,Field.checkedEdge (loc := loc) calls sub hit⟩

theorem scanned (j : Job obs) (calls : Borrow.Issued obs j.p ids n) (patience d : Nat) :
    Borrow.Sound (n+1) j (scan j.p j.f ids patience d) := by
  induction d with
  | zero =>
    intro st code a ok
    cases code <;> cases ok
    exact Borrow.empty
  | succ d ih =>
    intro st code a ok
    cases code with
    | nil => cases ok;exact Borrow.empty
    | cons x xs =>
      simp only [scan,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists] at ok
      obtain ⟨b,ys,hit,more⟩ := ok
      obtain ⟨prefix',eq,run⟩ := prefixOf calls ih hit
      rw [eq]
      split at more
      · cases ys <;> cases more
        rw [List.append_nil]
        exact run
      rename_i u next
      obtain ⟨_,tail,ret⟩ := Option.bind_eq_some_iff.mp more
      cases ret
      exact Borrow.thenDo run next (ih tail)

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

#print axioms prefixOf
#print axioms scanned
#print axioms issued
end Makoto.S1.HostReserve.StaticBox.Lap.Nested.Apart
