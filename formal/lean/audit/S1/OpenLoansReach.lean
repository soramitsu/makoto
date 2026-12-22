import OpenLoansRound

/-! Reconstruct the symbolic cut from a concrete loop prefix of
arbitrary length. The induction includes calls in the head, calls
before a targeted continue and calls after a nested loop. -/
namespace Makoto.S1.Mutable.OpenLoans
open Bridge Emit Owned
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open Extended (FitsStack Target Paths roundAt)
variable {ds : Table} {id site : Nat} {f : Fn} {old s t u : State} {a b : Cmd}
    {entry : Scope} {p : Cursor} {r : Paths} {ρ : Env}
    {k : Extended.Stack} {q : Arg} {fr : Target}
    {qs rank : List Formula}

theorem enterLoop (atFn : ds[id]? = some (.proc f)) (prior : Earlier ds id old)
    (live : Live ds id f old (.loop site a q qs rank b) s) :
    Anchored f old qs a b s s ∧
    ∀ t, Anchored f old qs a b s t → Iteration ds id f old site a q qs b t := by
  obtain ⟨entry,k,p,r,ρ,done,ok,stack,ctx⟩ := live
  rw [run] at done
  obtain ⟨_,done⟩ := unwrap done
  simp only [iterate,Option.bind_eq_bind,Option.bind_eq_some_iff] at done
  obtain ⟨ts,initial,cut,update,assumptions,assumed,before,rankAt,checked⟩ := done
  let top := cut.learn assumptions
  let target : Target := ⟨qs,rank,before⟩
  obtain ⟨_,head,valid,_⟩ := splitRound atFn checked ok
  have raised : Proved (bundle p f.base site "invariant_entry" ts true).supply := by
    have live : Proved cut.supply := (run_sound atFn a head).prior valid
    unfold Proved at live
    rwa [cutBy_raised update] at live
  refine ⟨⟨Emit.Frame.refl,ctx.frame,loop_entry ctx.frame.typed ctx.real initial raised⟩,?_⟩
  intro t atTop
  have live : ∀ i, (p.path.vars i).isSome → ∃ v, t i = some v := by
    intro i seen
    obtain ⟨term,hit⟩ := Option.isSome_iff_exists.mp seen
    exact Option.isSome_iff_exists.mp (atTop.1.2.1 i (by simp [ctx.real.2.2 i term hit]))
  obtain ⟨sc,σ,real,history⟩ := cutBy_sound
    (p := ⟨p.path,(bundle p f.base site "invariant_entry" ts true).supply⟩)
    ctx.scope ctx.real atTop.2.1.typed live (fun i _ => atTop.1.1 i) update
  have big := (cutBy_scope update ctx.scope).1.length_le
  obtain ⟨scTop,realTop⟩ := loop_head atTop.2.1.typed real sc assumed atTop.2.2
  have current : Context f old entry top t σ :=
    ctx.advance atTop.2.1 scTop realTop big (fun i lt => (history i lt).symm)
  have fit : FitsStack (target :: k) top.path := by
    intro x mem
    rcases List.mem_cons.mp mem with rfl | m
    · exact expr_list_scoped current.scope.2 (by simp) rankAt
    · exact fun y h => (stack _ m y h).mono big
  exact iteration atFn prior checked ok fit current

theorem loop (atFn : ds[id]? = some (.proc f)) (prior : Earlier ds id old)
    (live : Live ds id f old (.loop site a q qs rank b) s)
    (path : Rounds ds id f site a q b s t) :
    Anchored f old qs a b s t ∧ Iteration ds id f old site a q qs b t := by
  obtain ⟨start,step⟩ := enterLoop atFn prior live
  suffices result : Anchored f old qs a b s t from ⟨result,step t result⟩
  induction path with
  | start => exact start
  | snoc _ ran again ih =>
    obtain ⟨changes,h⟩ := (step _ ih).advance ran again
    exact ⟨ih.1.trans changes,h⟩

theorem descend (atFn : ds[id]? = some (.proc f)) (prior : Earlier ds id old)
    (live : Live ds id f old a s) (path : Child ds id f a s b t) : Live ds id f old b t := by
  cases path with
  | first => exact (seq atFn prior live).1
  | second ran => exact (seq atFn prior live).2 _ ran
  | yes hit => exact (branch atFn live).1 hit
  | no miss => exact (branch atFn live).2 miss
  | head path => exact (loop atFn prior live path).2.head
  | body path ran hit => exact ((loop atFn prior live path).2.body _ ran hit).1

theorem follow {c : Site} (atFn : ds[id]? = some (.proc f)) (prior : Earlier ds id old)
    (live : Live ds id f old a s) (path : WithinBody ds id f c t a s) :
    Live ds id f old (.atom c.step) t := by
  induction path with
  | here => exact live
  | under edge _ ih => exact ih (descend atFn prior live edge)

theorem reached {c : Site} {inv : Inventory} (matchInv : Matches ds inv)
    (valid : Valid inv.goals) (atFn : ds[id]? = some (.proc f)) (adm : pre f.base old)
    (path : At ds id f old c t) : Live ds id f old (.atom c.step) t :=
  follow atFn (fun j s _ h => all_entries matchInv valid j s h)
    (begin matchInv valid atFn adm) path

#print axioms enterLoop
#print axioms loop
#print axioms descend
#print axioms follow
#print axioms reached
end Makoto.S1.Mutable.OpenLoans
