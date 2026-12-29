import DataCallLocalLoans
import DataCallClauses

/-! Recover the usable index operands at a reached call from the
    current control and store invariant. Built-in console operations
    bypass ordinary lending and produce no separation claims. -/
namespace Makoto.S1.Raw.Full.Calls.Separation.Local
open Schema Static
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable {p : Program} {f g : Func} {args : List Arg} {dst : Option Nat}
  {ghosts : List Spec} {i : Nat} {s : State} {M : Nat → Nat} {c : Config Window}
  {x : Stmt} {k : Spine Window} {w next : Window}

theorem printed {out : Output} (ok : output g dst args ghosts = some out) :
    duties args = [] := by
  unfold output at ok
  split at ok <;> try contradiction
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,ok⟩ := ok
  split at ok <;> first | rfl | contradiction

theorem reached (inv : Inv places p M c s)
    (top : c.live.stack = .block w::k) (found : machine.fetch w = some (x,next))
    (kind : x.kind = .Call dst (.Fn i) args ghosts)
    (here : p.fns[s.live.fid]? = some f) (fn : p.fns[i]? = some g) :
    Ready s.live.store args := by
  cases print : printSite p dst i args ghosts with
  | some out =>
    simp only [printSite,fn,Option.bind_some] at print
    simp [Ready,printed print]
  | none =>
    cases read : readSite p dst i args ghosts with
    | true =>
      simp only [readSite,fn,Option.any_some] at read
      obtain ⟨_,_,rfl,_⟩ := readParts read
      simp [Ready,duties,pairs]
    | false =>
      obtain ⟨_,⟨h,st,stands,_,m,_,ok⟩,_⟩ := inv.both
      have eq : h = f := Option.some.inj (stands.fn.symm.trans here)
      subst h
      rw [top] at ok
      have view := machine.current w
      rw [found] at view
      have code : machine.rest w = x :: machine.rest next := by
        cases hh : machine.rest w <;> simp_all [uncons]
      have go : Flows places p f (x :: machine.rest next) st (dest places p f k) := by
        rw [← code]
        exact ok
      obtain ⟨_,one,_⟩ := splitBlock go
      obtain ⟨kind',site,span⟩ := x
      dsimp only at kind
      subst kind'
      simp only [stmt,Option.bind_eq_bind,Option.bind_eq_some_iff] at one
      obtain ⟨_,_,one⟩ := one
      simp only [action,Option.map_eq_some_iff] at one
      obtain ⟨_,one,_⟩ := one
      simp only [atomic,print,read,Bool.false_eq_true,if_false,callee,
        Option.bind_eq_bind,Option.bind_eq_some_iff] at one
      obtain ⟨_,_,_,_,_,rule,_⟩ := one
      exact ready m rule

#print axioms reached
end Makoto.S1.Raw.Full.Calls.Separation.Local
