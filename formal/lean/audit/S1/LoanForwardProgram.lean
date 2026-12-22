import LoanForwardCall

/-! Check one procedure by composing each segment with supplied scripts
at strictly lower ranks. The whole graph must agree with the supplied
scripts. There are no concrete frames in this test. -/
namespace Makoto.S1.Loans.Nested.Borrow.Forward
open Sequence Lengths Lengths.Calls Windows
set_option autoImplicit false
set_option maxHeartbeats 7000000

def collect (d : Env) (i : Nat) (f : Proc) (table : TableAt) (scripts : Scripts) :
    Scope → Domain → Block → Option Script
  | σ,live,.done xs => (localPart d.types f table σ live xs).map Segment.actions
  | σ,live,.call xs _ p rest => do
    let seg ← localPart d.types f table σ live xs
    let id ← childId p
    let child ← d.lookup id
    guard (feasible d i f child id seg.live)
    let after ← collect d i f table scripts (seg.scope.returned p) seg.live rest
    return seg.actions ++ scripts id ++ after

def item (p : Schema.Program) (g : Sequence.Graph) (rank : Nat → Nat) (tickets : Oracle)
    (scripts : Scripts) (i : Nat) :=
  match g.entries[i]?.join with
  | none => true
  | some (f,b) => (p.fns[i]?).any fun original =>
    decide (collect (g.env rank) i f (tickets i) scripts (scope original) (inputs f) b =
      some (scripts i))

def verify (p : Schema.Program) (g : Sequence.Graph) (rank : Nat → Nat) (tickets : Oracle)
    (scripts : Scripts) :=
  (List.range g.entries.length).all (item p g rank tickets scripts)

variable {d : Env} {σ : Scope} {live : Domain} {b : Block} {table : TableAt}
  {p : Schema.Program} {g : Sequence.Graph} {rank : Nat → Nat} {tickets : Oracle}
  {i : Nat} {f : Proc} {s : Frame} {result : Frame → Prop} {scripts : Scripts}
  {actions : Script}

theorem discharged (ok : collect d i f table scripts σ live b = some actions)
    (typed : Valid d.types f.slots s) (domain : occupied s = live)
    (complete : ∀ t, Valid d.types f.slots t → Returns f.formals s t →
      t 0 = effect actions (s 0) → result t) :
    Summary.obligations (post d scripts) d i f (empty i) result b s := by
  induction b generalizing σ live s actions with
  | done xs =>
    obtain ⟨seg,read,eq⟩ := Option.map_eq_some_iff.mp ok
    cases eq
    obtain ⟨t,ran,v,ret,_,wrote⟩ := segment i read typed domain
    exact ⟨t,ran,complete t v ret wrote⟩
  | call xs n call rest ih =>
    rw [collect] at ok
    obtain ⟨seg,read,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨id,childOk,ok⟩ := Option.bind_eq_some_iff.mp ok
    cases parsedPlan childOk
    obtain ⟨child,lookup,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,safe,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨tail,go,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    simp only [guard] at safe
    split at safe <;> try contradiction
    rename_i static
    obtain ⟨saved,ran,v,ret,live',wrote⟩ := segment i read typed domain
    obtain ⟨accepted,actual,seen⟩ := passed static v live'
    refine ⟨saved,child,ran,lookup,accepted,?_⟩
    intro out resumed spec back
    obtain ⟨v',kept,dom,writeChild⟩ := resume accepted v actual seen spec back
    apply ih go v' (dom.trans live')
    intro t final keep wroteTail
    apply complete _ final ((ret.trans kept).trans keep)
    rw [wroteTail,writeChild,wrote,compose,compose]

theorem origin (ok : Forward.verify p g rank tickets scripts = true)
    (seen : (g.env rank).lookup i = some f) :
    ∃ fn, p.fns[i]? = some fn ∧
      collect (g.env rank) i f (tickets i) scripts (scope fn) (inputs f) (g.env rank |>.code i) =
        some (scripts i) := by
  change (g.entries[i]?.join).map Prod.fst = some f at seen
  obtain ⟨⟨proc,b⟩,entry,eq⟩ := Option.map_eq_some_iff.mp seen
  cases eq
  have small : i < g.entries.length := by
    by_cases bad : i < g.entries.length
    · exact bad
    rw [List.getElem?_eq_none (Nat.le_of_not_gt bad)] at entry
    contradiction
  have passed := List.all_eq_true.mp ok i (List.mem_range.mpr small)
  rw [item,entry] at passed
  cases found : p.fns[i]? with
  | none => rw [found] at passed; contradiction
  | some fn =>
    rw [found] at passed
    refine ⟨_,rfl,?_⟩
    rw [show (g.env rank).code i = b by simp [Sequence.Graph.env,entry]]
    exact of_decide_eq_true passed

theorem emptySites (ts : Table) (f : Proc) (i : Nat) (σ : Scope) (block : Block) :
    sites ts f (empty i) σ block = true := by
  have localOK : ∀ (σ : Scope) (xs : Regions.Core.Locals), Calls.check ts f (empty i) σ xs = true := by
    intro init xs
    induction xs generalizing init with
    | nil => rfl
    | cons x rest ih =>
      cases x
      exact Bool.and_eq_true_iff.mpr ⟨rfl,ih _⟩
  induction block generalizing σ with
  | done xs => exact localOK _ xs
  | call xs _ _ _ ih => exact Bool.and_eq_true_iff.mpr ⟨localOK _ xs,ih _⟩

theorem closed (ok : Forward.verify p g rank tickets scripts = true) :
    Summary.Closed (post (g.env rank) scripts) (g.env rank) empty := by
  intro i f lookup s start
  obtain ⟨_,_,checked⟩ := Forward.origin ok lookup
  exact discharged checked start.valid (startOccupied start)
    (fun _ typed ret update => ⟨typed,ret,update⟩)

theorem sound (ok : Forward.verify p g rank tickets scripts = true) :
    Summary.Guarantee (post (g.env rank) scripts) (g.env rank) := by
  apply Summary.sound (p := p) _ (closed ok)
  intro i f lookup
  obtain ⟨fn,found,_⟩ := Forward.origin ok lookup
  exact ⟨_,found,emptySites _ _ _ _ _⟩

theorem release {raw : CoreBytes.Bytes} (read : CoreBytes.Projected raw Schema.decode p)
    (body : Sequence.graph p = some g) (ok : Forward.verify p g rank tickets scripts = true) :
    ∀ q, CoreBytes.Projected raw Schema.decode q →
      Sequence.graph q = some g ∧ Forward.verify q g rank tickets scripts = true ∧
      Summary.Guarantee (post (g.env rank) scripts) (g.env rank) := by
  intro q same
  cases read.unique same
  exact ⟨body,ok,Forward.sound ok⟩

end Makoto.S1.Loans.Nested.Borrow.Forward
