import FlowScope
import FlowFrame
import FlowRelease

namespace Makoto.S1.Bridge
open Emit Windows

variable {ds : Table} {inv : Inventory} {bytes : CoreBytes.Bytes}

-- For every decoded procedure the complete inventory covers the symbolic
-- execution starting with exactly its own parameters and requirements.
theorem Matches.procedure {id : Nat} {f : Proc}
    (decoded : CoreBytes.Projected bytes decodeFlow ds)
    (matched : Matches ds inv) (valid : Valid inv.goals) (atIndex : ds[id]? = some (.proc f)) :
    ∃ p raw ss t reqs w, CoreBytes.Projected bytes Schema.decode p ∧
      p.fns[id]? = some raw ∧ raw.body = some ss ∧ sourceSites ss = flowSites f.body ∧
      (List.range f.arity).foldlM (fun s i => write s f i none) {} = some t ∧
      f.requires.mapM (expr t.path.vars none) = some reqs ∧
      run ds f f.body (t.learn reqs) = some (none,w) ∧ Proved w := by
  obtain ⟨p,read,seen,_⟩ := projected decoded
  obtain ⟨raw,ss,source,body,_,_,_,sites,_⟩ := Bridge.procedure seen atIndex
  obtain ⟨t,reqs,w,init,terms,step,ok⟩ :=
    procedure_goals matched.raw valid (List.mem_of_getElem? atIndex)
  exact ⟨p,raw,ss,t,reqs,w,read,source,body,sites,init,terms,step,ok⟩

namespace Emit
variable {f : Proc} {id site : Nat} {test : Arg} {a b : Stmt}
    {p : Cursor} {s t : State} {ρ : Env} {exit : Option Path} {u : Supply}

-- A realized input plus the reached arm is sufficient. The opposite arm
-- need only have been symbolically executed, even when it is unreachable.
theorem reached_join {out : Path}
    (done : run ds f (.branch site test a b) p = some (some out,u))
    (scope : Scoped p.path) (real : Realizes p.path s ρ) (typed : Typed f t)
    (goodTest : good f s test true)
    (arm : ∀ c enter final supply, run ds f c enter = some (some final,supply) →
      ((c = a ∧ read s test = 1) ∨ (c = b ∧ read s test = 0)) →
      Realizes enter.path s ρ →
      ∃ σ : Env, (∀ i, i < enter.path.decls.length → ρ i = σ i) ∧ Realizes final t σ) :
    ∃ σ, Realizes out t σ ∧ ∀ i, i < p.path.decls.length → σ i = ρ i := by
  obtain ⟨v,_,w,_,z,tested,left,right,_,cases⟩ := branch_parts done
  rcases cases with ⟨_,_,impossible⟩ | ⟨l,r,q,rfl,rfl,eq,merged⟩
  · contradiction
  cases Option.some.inj eq
  have sv := argument_scoped scope tested
  have val := (argument_value real tested).2
  have yl := guard_scoped (p := p) (b := true) scope sv
  have nr := guard_scoped (p := p) (b := false) scope sv
  obtain ⟨pl,sl⟩ := run_scoped left yl
  obtain ⟨pr,sr⟩ := run_scoped right nr
  let yes := Term.eq v (.bool true)
  let no := Term.eq v (.bool false)
  have sy : Within p.path.decls.length yes := ⟨sv,trivial⟩
  have sn : Within p.path.decls.length no := ⟨sv,trivial⟩
  have result (σ : Env) (same : ∀ i, i < p.path.decls.length → ρ i = σ i)
      (used : (yes.holds σ ∧ ¬ no.holds σ ∧ Realizes l t σ) ∨
        (no.holds σ ∧ ¬ yes.holds σ ∧ Realizes r t σ)) :
      ∃ τ, Realizes q.path t τ ∧ ∀ i, i < p.path.decls.length → τ i = ρ i := by
    obtain ⟨_,τ,reached,back⟩ := merge_sound merged scope sl sr sy sn pl pr
      (real.stable scope same).2.1 typed used
    exact ⟨τ,reached,fun i h => (back i h).trans (same i h).symm⟩
  have learn (x : Term) (h : x.holds ρ) : Realizes (p.learn [x]).path s ρ := by
    refine ⟨real.1,?_,real.2.2⟩
    intro t m
    rcases List.mem_append.mp m with old|one
    · exact real.2.1 _ old
    · cases List.mem_singleton.mp one; exact h
  have flag : read s test = 0 ∨ read s test = 1 := goodTest.2.2
  rcases flag with zero|one
  · obtain ⟨σ,same,reached⟩ := arm _ _ _ _ right (.inr ⟨rfl,zero⟩)
      (learn no (by simp [no,Term.holds,Term.val,val,zero]))
    apply result σ same
    have atTest := (sv.stable same).symm.trans (val.trans zero)
    exact .inr ⟨by simp [no,Term.holds,Term.val,atTest],
      by simp [yes,Term.holds,Term.val,atTest], reached⟩
  · obtain ⟨σ,same,reached⟩ := arm _ _ _ _ left (.inl ⟨rfl,one⟩)
      (learn yes (by simp [yes,Term.holds,Term.val,val,one]))
    apply result σ same
    have atTest := (sv.stable same).symm.trans (val.trans one)
    exact .inl ⟨by simp [yes,Term.holds,Term.val,atTest],
      by simp [no,Term.holds,Term.val,atTest], reached⟩

theorem reached_head {qs : List Formula} {rank : List Formula}
    (done : run ds f (.loop site a test qs rank b) p = some (exit,u)) (ok : Proved u)
    (scope : Scoped p.path) (real : Realizes p.path s ρ) (typed : Typed f s)
    (rounds : Rounds ds id f site a test b s t) (assumed : clauses t none qs) :
    clauses s none qs ∧
    ∃ preHead h w σ, run ds f a preHead = some (some h,w) ∧ Proved w ∧
      Scoped preHead.path ∧ Realizes preHead.path t σ ∧
      ∀ i, i < p.path.decls.length → σ i = ρ i := by
  obtain ⟨entry,fresh,assumptions,_,h,w,_,_,_,_,_,invs,start,update,compiled,_,first,proved,_⟩ :=
    loop_goals done ok
  refine ⟨loop_entry typed real invs start,?_⟩
  obtain ⟨sc,σ,active,stable⟩ := cut_reached
    (p := ⟨p.path,(bundle p f site "invariant_entry" entry true).supply⟩) scope real typed rounds update
  obtain ⟨scopedHead,realHead⟩ := loop_head (rounds.frame.2.2 typed) active sc compiled assumed
  exact ⟨fresh.learn assumptions,h,w,σ,first,proved,scopedHead,realHead,stable⟩

end Emit
end Makoto.S1.Bridge
