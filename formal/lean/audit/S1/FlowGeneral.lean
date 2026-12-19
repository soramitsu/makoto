import FlowCompose
import FlowIteration
import FlowSteps
import FlowEntry
import FlowStatic

/-! Total correctness for every decoded word table passing the static
checks and reproducing the supplied, valid rules-2 inventory. No program
shape, path valuation, loop invariant proof or call witness is supplied
by the observer. -/
namespace Makoto.S1.Bridge.Local

theorem of_entries {p : Program State Int}
    (all : ∀ i s, (p.lookup i).pre s → Triple p (p.lookup i).body s (returns (p.lookup i) s)) :
    Correct p := by
  constructor
  · intro i s adm t x g r
    obtain ⟨seen,cut|out⟩ := (all i s adm).2 _ _ _ r
    · exact ⟨seen,.inl cut⟩
    · cases x with
      | ret v => exact ⟨seen,.inr ⟨v,rfl,out⟩⟩
      | _ => contradiction
  · intro i s adm _
    obtain ⟨term,safe⟩ := all i s adm
    obtain ⟨t,x,g,r,last⟩ := term.completes
    obtain ⟨seen,endState⟩ := safe _ _ _ r
    have out := endState.resolve_left last
    cases x with
    | ret v => exact ⟨term,t,v,g,r,seen,out⟩
    | _ => contradiction

end Makoto.S1.Bridge.Local

namespace Makoto.S1.Bridge.Total
open Emit Windows

variable {ds : Table} {id : Nat} {f : Proc} {inv : Inventory} {bytes : CoreBytes.Bytes}

theorem models {cmd : Stmt} (legal : Static ds id f cmd)
    (snap : Snapshot f) (prior : Earlier ds id) : Models ds id f cmd := by
  induction cmd with
  | skip => exact models_skip
  | put => exact models_put legal
  | check => exact models_check
  | binary => exact models_binary legal
  | ret => exact models_ret legal snap
  | call => exact models_call legal prior
  | seq _ _ a b => exact models_seq (a legal.1) (b legal.2)
  | branch _ _ _ _ a b => exact models_branch legal.1 (a legal.2.1) (b legal.2.2)
  | loop _ _ _ _ _ _ h b => exact models_loop legal (h legal.2.2.1) (b legal.2.2.2)
  | brk | cont => exact False.elim legal

theorem verified (strict : allowed ds = true) (matched : Matches ds inv)
    (goals : Valid inv.goals) (member : ds[id]? = some (.proc f)) :
    Verified ds id f := by
  generalize order : priority ds id = n
  induction n using Nat.strongRecOn generalizing id f with
  | ind n earlier =>
    obtain ⟨legal,params,snap⟩ := allowed_proc strict member
    have prior : Earlier ds id := fun _ _ lt atJ => earlier _ (order ▸ lt) atJ rfl
    obtain ⟨t,reqs,w,init,compiled,done,valid⟩ :=
      procedure_goals matched.raw goals (List.mem_of_getElem? member)
    intro s adm
    obtain ⟨typed,scope,ρ,real⟩ := initialize_path params adm init compiled
    have same : Same f s s := fun _ _ => rfl
    apply (models legal snap prior done valid scope typed same real).mono
    intro y x out
    cases x with
    | ret => exact out.2
    | _ => simp [Output] at out

private theorem all_entries (all : ∀ {i f}, ds[i]? = some (.proc f) → Verified ds i f)
    (i : Nat) (s : State) (adm : ((program ds).lookup i).pre s) :
    Triple ds ((program ds).lookup i).body s (returns ((program ds).lookup i) s) := by
  cases atI : ds[i]? with
  | none => simp [program,atI] at adm
  | some item =>
    cases item with
    | external => simp [program,atI] at adm
    | proc f =>
      rw [lookup atI] at adm ⊢
      exact all atI s adm
    | entry =>
      simp only [program,atI]
      refine ⟨.ret,?_⟩
      intro t x g r
      cases r
      · exact ⟨trivial,.inl rfl⟩
      · exact ⟨trivial,.inr rfl⟩

theorem of_verified (entries : ∀ {i f}, ds[i]? = some (.proc f) → Verified ds i f) :
    Correct (program ds) := by
  exact Local.of_entries (all_entries entries)

theorem correct (strict : allowed ds = true) (matched : Matches ds inv)
    (goals : Valid inv.goals) : Correct (program ds) :=
  of_verified (verified strict matched goals)

theorem released (source : CoreBytes.Projected bytes decodeFlow ds)
    (strict : allowed ds = true) (matched : Matches ds inv) (goals : Valid inv.goals) :
    ∀ q, CoreBytes.Projected bytes decodeFlow q → Correct (program q) := by
  intro q read
  cases source.unique read
  exact correct strict matched goals

theorem decoded (source : CoreBytes.Projected bytes decodeFlow ds)
    (strict : allowed ds = true) (matched : Matches ds inv) (goals : Valid inv.goals) :
    ∃ p, CoreBytes.Projected bytes Schema.decode p ∧
      ∀ q, CoreBytes.Projected bytes Schema.decode q →
        interpret q = some ds ∧ ds.length = q.fns.length ∧ Correct (program ds) := by
  obtain ⟨p,parsed,lowered,count⟩ := projected source
  refine ⟨p,parsed,?_⟩
  intro q read
  cases parsed.unique read
  exact ⟨lowered,count.symm,correct strict matched goals⟩

end Makoto.S1.Bridge.Total
