import LoanForwardOrigins

/-! Traverse actual finite derivations, including child derivations and
the caller continuation. Every selected premise gets a valuation in its
own pre-state. An alias is bound to the preceding call's output slot. -/
namespace Makoto.S1.Loans.Nested.Borrow.Forward
open Sequence Lengths
set_option autoImplicit false
set_option maxHeartbeats 7000000

inductive Trace (p : Schema.Program) (d : Env) (tickets : Oracle) :
    Nat → Proc → Scope → Option Nat → Option Value → Block → Frame → Frame → Prop
  | done {i f σ prev posted xs s t final} :
      LocalTrace d.types i f (tickets i) σ prev posted s xs t final →
      Trace p d tickets i f σ prev posted (.done xs) s t
  | call {i f σ prev posted xs n id rest s saved out resumed t final child fn} :
      LocalTrace d.types i f (tickets i) σ prev posted s xs saved final →
      p.fns[id]? = some fn → d.lookup id = some child → d.rank id < d.rank i →
      Checked (ctx d.toWorld f child) (plan id) saved →
      Starts d.toWorld child (arguments (plan id) saved) →
      Trace p d tickets id child (scope fn) none none (d.code id) (arguments (plan id) saved) out →
      Return (plan id) saved out resumed →
      Trace p d tickets i f (final.returned (plan id)) (some n) (out 0) rest resumed t →
      Trace p d tickets i f σ prev posted (.call xs n (plan id) rest) s t

def CheckedGraph (p : Schema.Program) (d : Env) (tickets : Oracle) (scripts : Scripts) :=
  ∀ i f, d.lookup i = some f →
    ∃ fn, p.fns[i]? = some fn ∧
      collect d i f (tickets i) scripts (scope fn) (inputs f) (d.code i) = some (scripts i) ∧
      links (tickets i) none (d.code i) = true

variable {p : Schema.Program} {g : Sequence.Graph} {rank : Nat → Nat} {tickets : Oracle}
  {d : Env} {scripts : Scripts} {i : Nat} {f : Proc} {s t : Frame} {σ : Scope}
  {prev : Option Nat} {posted : Option Value} {b : Block} {live : Domain} {actions : Script}

theorem Trace.steps (history : Trace p d tickets i f σ prev posted b s t) : Steps d i f b s t := by
  induction history with
  | done localPart => exact .done localPart.1
  | call prefixPart _ lookup small check entry _ back _ child rest =>
    exact .call prefixPart.1 lookup small check entry child back rest

theorem account (all : CheckedGraph p d tickets scripts) (path : Steps d i f b s t)
    (ok : collect d i f (tickets i) scripts σ live b = some actions)
    (linked : links (tickets i) prev b = true)
    (typed : Valid d.types f.slots s) (domain : occupied s = live)
    (prior : Connected prev posted s) :
    Valid d.types f.slots t ∧ Returns f.formals s t ∧ t 0 = effect actions (s 0) ∧
    Trace p d tickets i f σ prev posted b s t := by
  induction path generalizing σ live actions prev posted with
  | done ran =>
    obtain ⟨seg,read,eq⟩ := Option.map_eq_some_iff.mp ok
    cases eq
    obtain ⟨v,kept,_,update,trace⟩ := localized read linked typed domain prior ran
    exact ⟨v,kept,update,.done trace⟩
  | @call i f xs n call rest child s saved out resumed t ran lookup small check entry _ back _
      childProof tailProof =>
    rw [collect] at ok
    obtain ⟨seg,read,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨id,childOk,ok⟩ := Option.bind_eq_some_iff.mp ok
    cases parsedPlan childOk
    obtain ⟨_,target,ok⟩ := Option.bind_eq_some_iff.mp ok
    cases Option.some.inj (lookup.symm.trans target)
    obtain ⟨_,safe,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨tail,go,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    simp only [guard] at safe
    split at safe <;> try contradiction
    rename_i static
    obtain ⟨head,remaining⟩ := Bool.and_eq_true_iff.mp linked
    obtain ⟨v,ret,live',wrote,localTrace⟩ := localized read head typed domain prior ran
    obtain ⟨accepted,actual,seen⟩ := passed static v live'
    obtain ⟨fn,src,body,names⟩ := all _ _ lookup
    obtain ⟨valid,returns,effectChild,trace⟩ :=
      childProof (posted := none) body names entry.valid (startOccupied entry) (fun _ h => by contradiction)
    have spec : post d scripts id child (arguments (plan id) saved) out := ⟨valid,returns,effectChild⟩
    obtain ⟨v',kept,dom,writeChild⟩ := resume accepted v actual seen spec back
    have connected : Connected (some n) (out 0) resumed := by
      intro _ _
      rw [effectChild,actual,writeChild]
      rfl
    obtain ⟨final,keep,wroteTail,traceRest⟩ :=
      tailProof go remaining v' (dom.trans live') connected
    refine ⟨final,(ret.trans kept).trans keep,?_,
      .call localTrace src lookup small check entry trace back traceRest⟩
    rw [wroteTail,writeChild,wrote,compose,compose]

theorem checkedGraph (ok : Forward.verify p g rank tickets scripts = true)
    (linked : audited g tickets = true) : CheckedGraph p (g.env rank) tickets scripts := by
  intro i f lookup
  obtain ⟨fn,source,pass⟩ := Forward.origin ok lookup
  refine ⟨fn,source,pass,?_⟩
  have small : i < g.entries.length := by
    by_cases inside : i < g.entries.length
    · exact inside
    change (g.entries[i]?.join).map Prod.fst = some f at lookup
    rw [List.getElem?_eq_none (Nat.le_of_not_gt inside)] at lookup
    contradiction
  exact List.all_eq_true.mp linked i (List.mem_range.mpr small)

def Covered (p : Schema.Program) (d : Env) (tickets : Oracle) (scripts : Scripts) :=
  Summary.Guarantee (post d scripts) d ∧
  ∀ i f, d.lookup i = some f → ∀ s, Starts d.toWorld f s →
    ∃ fn t, p.fns[i]? = some fn ∧ Summary.Result (post d scripts) d i f s t ∧
      Trace p d tickets i f (scope fn) none none (d.code i) s t

theorem coverage (ok : Forward.verify p g rank tickets scripts = true)
    (linked : audited g tickets = true) : Covered p (g.env rank) tickets scripts := by
  have all := checkedGraph ok linked
  have guarantee := Forward.sound ok
  refine ⟨guarantee,?_⟩
  intro i f lookup s start
  obtain ⟨fn,source,pass,names⟩ := all _ _ lookup
  obtain ⟨t,res⟩ := guarantee.returns _ _ lookup _ start
  obtain ⟨_,_,_,history⟩ :=
    account (posted := none) all res.final.steps pass names start.valid (startOccupied start)
      (fun _ h => by contradiction)
  exact ⟨fn,t,source,res,history⟩

end Makoto.S1.Loans.Nested.Borrow.Forward
