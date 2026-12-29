import DataCallAsk
import DataCallBytes
import DataCallSeparation

/-! The decoded heap preconditions suffice for the intrinsic side of
    `Sound`. Derive formation of the actual request from the statement
    checker and the caller's store before using the contract. -/
namespace Makoto.S1.Raw.Full.Calls.Separation
open Schema Static
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

variable {p : Program} {f g : Func} {s : Store} {st u : St}
  {i : Nat} {args : List Arg} {dst : Option Nat} {ghosts : List Spec}

/-- Only the callee's parameter and local tables matter for lending.
    In particular, checking the types does not use its preconditions. -/
def layout (g : Func) : Func := {g with intrinsic := none}

theorem sameLayout (p : Program) (f g : Func) (st : St) (args : List Arg) :
    places p f st (layout g) args = places p f st g args := by
  have eq (w : St) (k : Nat) (ps : List Param) (xs : List Arg) :
      lendManyWith p f (layout g) st false w k ps xs = lendManyWith p f g st false w k ps xs := by
    induction ps generalizing w k xs with
    | nil => cases xs <;> rfl
    | cons x rest ih =>
      cases xs with
      | nil => rfl
      | cons a tail =>
        simp only [lendManyWith,ih]
        rfl
  simp only [places,placesWith,eq]
  rfl

/-- For operations requiring a check, match the entire list of decoded
    `requires` to the published list and establish those clauses on the
    request built from the lent values. No operation permission is assumed. -/
def Clauses (p : Program) (g : Func) (s : Store) (args : List Arg) : Prop :=
  ∀ op, opOf g = some op → demands op = true →
    (∃ t spelling row, Heap.Contracts.record t spelling op = some row ∧ row.requires = g.requires) ∧
    ∀ vs looks back t c, lend p (elems p g) s 0 g.params args = some (vs,looks,back,t) →
      request op vs = some c → Heap.Contracts.clauses (Heap.Contracts.entry c) g.requires

theorem allowed (ty : Closed p f) (models : Models p f st s)
    (fn : p.fns[i]? = some g) (ok : callee places p f st dst i args ghosts = some u)
    (quiet : gentle f (.Call dst (.Fn i) args ghosts) = true)
    (apart : Disjoint s args) (pre : Clauses p g s args) : Asks p g s args := by
  intro op vs looks back t is given
  cases need : demands op with
  | false => exact undemanding need
  | true =>
    simp only [callee,Option.bind_eq_bind,Option.bind_eq_some_iff,guarded] at ok
    obtain ⟨g',fn',_,⟨which,_⟩,z,rule,_⟩ := ok
    rw [fn] at fn'; cases fn'
    have nat : native p g = true := which.resolve_left (by simp [opBody is])
    obtain ⟨op',e,is',decl,count,prof,_,_⟩ := nativeParts nat
    rw [is] at is'; cases is'
    obtain ⟨_,ty',frame⟩ := declaredParts decl
    have side : Sound p f (layout g) s args := by
      refine ⟨apart,?_⟩
      intro op' _ _ _ _ tag
      simp [layout,opOf,opBody is] at tag
    rw [← sameLayout] at rule
    obtain ⟨ws,_,_,_,lent,_,_,_,types,_⟩ :=
      placesLend.ok (g := layout g) ty ⟨ty'.locals,ty'.ret⟩ models frame rule (quietArgs quiet).2 side
    change lend p (elems p g) s 0 g.params args = some _ at lent
    rw [given] at lent; cases lent
    have len := lendLength given
    obtain ⟨c,read,tag,formed⟩ := requested (p := p) (vs := vs) prof (by simp [len,count]) (by
      intro k v ty at' decl
      simp only [List.getElem?_map,Option.map_eq_some_iff] at decl
      obtain ⟨d,decl,rfl⟩ := decl
      exact types k v d at' decl)
    obtain ⟨⟨_,_,row,published,same⟩,holds⟩ := pre op is need
    subst tag
    rw [← same] at holds
    exact permitsPre read ((Heap.Contracts.requires_iff published).mp ⟨formed,holds _ _ _ _ _ given read⟩)

theorem sound {c : Config Window} {state : State} {M : Nat → Nat} {w next : Window}
    {x : Stmt} {k : Spine Window}
    (inv : Inv places p M c state)
    (top : c.live.stack = .block w::k) (found : machine.fetch w = some (x,next))
    (kind : x.kind = .Call dst (.Fn i) args ghosts)
    (here : p.fns[state.live.fid]? = some f) (fn : p.fns[i]? = some g)
    (apart : Disjoint state.live.store args) (pre : Clauses p g state.live.store args) :
    Sound p f g state.live.store args := by
  refine ⟨apart,?_⟩
  cases tag : opOf g with
  | none =>
    intro _ _ _ _ _ no
    rw [tag] at no
    contradiction
  | some op =>
    obtain ⟨_,⟨h,st,stands,good,m,_,ok⟩,_⟩ := inv.both
    have eq : h = f := Option.some.inj (stands.fn.symm.trans here)
    subst h
    rw [top] at ok
    have view := machine.current w
    rw [found] at view
    have code : machine.rest w = x :: machine.rest next := by
      cases hh : machine.rest w <;> simp_all [uncons]
    have go : Flows places p f (x :: machine.rest next) st (dest places p f k) := by rw [← code]; exact ok
    obtain ⟨_,one,_⟩ := splitBlock go
    obtain ⟨kind',site,span⟩ := x
    dsimp only at kind
    subst kind'
    simp only [stmt,Option.bind_eq_bind,Option.bind_eq_some_iff,guarded] at one
    obtain ⟨_,quiet,one⟩ := one
    simp only [action,Option.map_eq_some_iff] at one
    obtain ⟨_,one,_⟩ := one
    have noPrint : printSite p dst i args ghosts = none := by
      simp only [printSite,fn,Option.bind_some]
      cases h : output g dst args ghosts with
      | none => rfl
      | some out => rw [(outputBody h).2] at tag; contradiction
    have noRead : readSite p dst i args ghosts = false := by simp [readSite,fn,readTarget,tag]
    simp only [atomic,noPrint,noRead,Bool.false_eq_true,if_false] at one
    exact allowed (functionParts good).2.1 m fn one quiet apart pre

#print axioms allowed
#print axioms sound
end Makoto.S1.Raw.Full.Calls.Separation
