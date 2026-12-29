import DataCallScanVerify
import DataGoalRule

/-! Choose the argument rule at each site. Calls with arithmetic
    obligations use places and checked rows. Other calls can lend
    ordinary places, constants or freshly allocated scratch buffers. -/
namespace Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView
open Schema Goal
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

namespace Mixed

open Static
variable {p : Program} {f g : Func} {xs : List Arg} {b : Budget}
    {c : Config Window} {s : State} {M : Nat → Nat} {sites : List Site}

/-- Preserve the existing value, workspace and ordinary-place decisions.
    A constant slice may coexist with loans of caller places. Such a
    slice has no caller origin to restore. -/
def ordinary : Rule := otherwise handed (sureWith true)

theorem ordinaryLend : Lends ordinary (fun _ _ _ _ _ => True) :=
  otherwiseLend handedLend (sureWithLend true)

def rule : Rule := fun p f st g xs =>
  if Scan.needed g xs then places p f st g xs else ordinary p f st g xs

def needs : Needs := fun p f g s xs => Scan.needed g xs = true → Sound p f g s xs

theorem lends : Lends rule needs where
  asks := by
    intro p f g st u s xs nat ok due
    unfold rule at ok
    split at ok
    · exact placesLend.asks nat ok (due ‹_›)
    · exact ordinaryLend.asks nat ok trivial
  ok := by
    intro p f g st u s xs ty own models sig ok far due
    unfold rule at ok
    split at ok
    · exact placesLend.ok ty own models sig ok far (due ‹_›)
    · exact ordinaryLend.ok ty own models sig ok far trivial

theorem prior {st u : St} (silent : Scan.needed g xs = false)
    (passed : handed p f st g xs = some u) : rule p f st g xs = some u := by
  simp [rule,silent,ordinary,otherwise,passed]

theorem withLiteral {st u : St} (silent : Scan.needed g xs = false)
    (first : handed p f st g xs = none) (check : placesWith true p f st g xs = some u) :
    rule p f st g xs = some u := by
  have no : (duties xs).isEmpty = true ∧ (opOf g).any demands = false := by
    simpa [Scan.needed] using silent
  simp [rule,silent,ordinary,otherwise,first,sureWith,no.1,no.2,guard,check]

theorem plain (need : Scan.needed g xs = true)
    {dst : Option Nat} {ghosts : List Spec} {i : Nat} (fn : p.fns[i]? = some g) :
    printSite p dst i xs ghosts = none ∧ readSite p dst i xs ghosts = false := by
  constructor
  · simp only [printSite,fn,Option.bind_some]
    cases score : output g dst xs ghosts with
    | none => rfl
    | some v => simp [Scan.needed,Local.printed score,(outputBody score).2] at need
  · apply Bool.eq_false_iff.mpr
    intro score
    simp only [readSite,fn,Option.any_some] at score
    obtain ⟨_,_,rfl,_,tag,_⟩ := readParts score
    simp [Scan.needed,tag,duties,pairs] at need

theorem checked {w next : Window} {k : Spine Window} {x : Stmt}
    {dst : Option Nat} {ghosts : List Spec} {i : Nat}
    (inv : Inv rule p M c s) (top : c.live.stack = .block w::k)
    (found : machine.fetch w = some (x,next)) (kind : x.kind = .Call dst (.Fn i) xs ghosts)
    (here : p.fns[s.live.fid]? = some f) (fn : p.fns[i]? = some g)
    (need : Scan.needed g xs = true) :
    ∃ st u, Closed p f ∧ Models p f st s.live.store ∧
      gentle f (.Call dst (.Fn i) xs ghosts) = true ∧
      callee places p f st dst i xs ghosts = some u := by
  obtain ⟨_,⟨h,st,stands,good,model,_,ok⟩,_⟩ := inv.both
  cases Option.some.inj (stands.fn.symm.trans here)
  rw [top] at ok
  have view := machine.current w
  rw [found] at view
  have code : machine.rest w = x :: machine.rest next := by
    cases hh : machine.rest w <;> simp_all [uncons]
  have go : Flows rule p f (x :: machine.rest next) st (dest rule p f k) := by rw [← code]; exact ok
  obtain ⟨_,one,_⟩ := splitBlock go
  obtain ⟨kind',site,span⟩ := x
  dsimp only at kind
  subst kind'
  simp only [stmt,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded] at one
  obtain ⟨_,quiet,one⟩ := one
  simp only [action,Option.map_eq_some_iff] at one
  obtain ⟨u,one,_⟩ := one
  obtain ⟨print,read⟩ := plain (dst := dst) (ghosts := ghosts) need fn
  refine ⟨st,u,(functionParts good).2.1,model,quiet,?_⟩
  simpa only [atomic,print,read,Bool.false_eq_true,if_false,callee,fn,Option.bind_eq_bind,
    Option.bind_some,rule,need,if_true]
    using one


variable [Meaning]

theorem owes (cert : ∀ a ∈ sites, Checked a p) (inv : Inv rule p M c s)
    (facts : Facts sites p c s) : Owes needs p c s := by
  intro w k x next dst i args ghosts f g top found kind here fn need
  obtain ⟨st,u,ty,model,quiet,loan⟩ := checked inv top found kind here fn need
  have due : duties args ≠ [] ∨ ∃ op, opOf g = some op ∧ demands op = true := by
    simpa only [Scan.needed,Bool.or_eq_true,Bool.not_eq_true',List.isEmpty_eq_false_iff,
      Option.any_eq_true] using need
  obtain ⟨a,mem,caller,_,target,rfl,path⟩ := facts w k x next dst i args ghosts f g top found kind here fn due
  have ok := cert a mem
  have desc := describes (g := g) inv here ok caller path
  have pre := clauses inv here fn ok.valid caller target desc
  obtain ⟨ρ,sim,fit,known,_⟩ := desc
  obtain ⟨f',src,made,valid⟩ := ok.valid.1
  rw [caller,here] at src
  cases src
  have ready : Local.Ready s.live.store a.args := by
    simp only [callee,fn,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff] at loan
    obtain ⟨_,_,_,pass,_⟩ := loan
    exact Local.ready model pass
  have apart := (Local.exactRows sim ready made).mp (valid ρ fit known)
  exact ⟨apart,allowed ty model fn loan quiet apart pre⟩

#print axioms ordinaryLend
#print axioms prior
#print axioms withLiteral
#print axioms lends
#print axioms plain
#print axioms checked
#print axioms owes
end Mixed
end Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView
