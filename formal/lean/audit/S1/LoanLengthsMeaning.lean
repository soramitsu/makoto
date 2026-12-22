import LoanLengthsCalls

/-! At a whole-root return, the callee's final referent is the value
reinstalled in the caller. Interpret a congruence link as equality of
actual values. Interpret a length fact by *reading* the projected array
in that valuation. This does not require the rest of the VC context. -/
namespace Makoto.S1.Loans.Nested.Borrow.Lengths
open Sequence
set_option autoImplicit false
set_option maxHeartbeats 5000000

abbrev Valuation := Nat → Option Value

def measured (ρ : Valuation) (s : Frame) (p : Place) (i : Nat) :=
  extent (setSlot s p.root (ρ i)) p

def satisfies (ρ : Valuation) (s : Frame) (p : Place) (l : Layout) : Fact → Prop
  | .alias i j => ρ i = ρ j
  | .length a n => a.names = l.names ∧ measured ρ s p a.root = some n

def lengths (ρ : Valuation) (s : Frame) (p : Place) (l : Layout) (a : Address) : Nat :=
  if a.names = l.names then (measured ρ s p a.root).getD 0 else 0

structure Realized (t : Ticket) (s : Frame) (p : Place) (l : Layout) (w : Cap)
    (ρ : Valuation) : Prop where
  root : ρ t.raw.root = s p.root
  support : ∀ f ∈ t.raw.required l,
    (∃ h ∈ t.raw.hyps, Positive f h) ∧ satisfies ρ s p l f
  comparison : ∃ n, extent s p = some n ∧ w.holds n

variable {t : Ticket} {id binder : String} {ts : Table} {ls : Slots}
  {s saved out resumed : Frame} {p : Place} {l : Layout} {w : Cap} {ρ : Valuation}
  {c j : Nat} {plan : Mixed.Plan} {x : Value}

theorem interpret {f : Fact} (holds : satisfies ρ s p l f) :
    denotes (lengths ρ s p l) f := by
  cases f with
  | alias i j =>
    change ρ i = ρ j at holds
    intro names
    simp only [lengths,measured,holds]
  | length a n =>
    obtain ⟨fields,width⟩ := holds
    simp [denotes,lengths,fields,width]

private theorem snapshot (seen : ρ j = s p.root) : measured ρ s p j = extent s p := by
  have same : setSlot s p.root (ρ j) = s := by
    funext i
    by_cases eq : i = p.root <;> simp [setSlot,eq,seen]
  rw [measured,same]

private theorem holds {start : Nat} {via : List Nat}
    (width : extent s p = some l.width)
    (bound : ∀ i ∈ start :: via, ρ i = s p.root) :
    ∀ f ∈ chain l.names l.width start via, satisfies ρ s p l f := by
  induction via generalizing start with
  | nil =>
    intro f mem
    cases List.mem_singleton.mp mem
    exact ⟨rfl,(snapshot (bound start List.mem_cons_self)).trans width⟩
  | cons i rest ih =>
    intro f mem
    rcases List.mem_cons.mp mem with rfl | rest
    · exact (bound _ List.mem_cons_self).trans
        (bound _ (List.mem_cons_of_mem _ List.mem_cons_self)).symm
    · exact ih (fun j yes => bound j (List.mem_cons_of_mem _ yes)) f rest

theorem realize (grant : t.check id binder l w = some ())
    (path : layout ts ls p = some l) (typed : Valid ts ls s)
    (live : occupied s p.root = true)
    (bound : ∀ i ∈ t.raw.root :: t.raw.via, ρ i = s p.root) :
    Realized t s p l w ρ := by
  have read := size path typed live
  have support := holds read bound
  have selected := select grant
  have compared := selected.interpretation (lengths ρ s p l)
    (fun f mem => interpret (support f mem))
  have here := bound _ List.mem_cons_self
  refine ⟨here,fun f mem => ⟨selected.original f mem,support f mem⟩,l.width,read,?_⟩
  simpa [lengths,snapshot here,read] using compared

def direct (t : Ticket) (s : Frame) (p : Place) : Valuation :=
  fun i => if i = t.raw.root then s p.root else none

theorem localRealized (grant : t.check id binder l w = some ())
    (path : layout ts ls p = some l) (typed : Valid ts ls s)
    (live : occupied s p.root = true) (simple : t.raw.via = []) :
    Realized t s p l w (direct t s p) := by
  apply realize grant path typed live
  simp [simple,direct]

def whole (c root : Nat) : Loan := ⟨c,⟨root,[]⟩,true,false⟩

theorem returnedValue {root : Nat} (reply : Return plan saved out resumed)
    (loan : whole c root ∈ plan.loans) (posted : out c = some x) :
    resumed root = some x := by
  have read := reply.completed.reads _ loan
  rw [←reply.same] at read
  change Loans.read resumed (whole c root) = out c at read
  rw [posted] at read
  cases atRoot : resumed root with
  | none => simp [Loans.read,whole,readView,view,atRoot] at read
  | some v =>
    cases live : v.allowed .read <;>
      simp [Loans.read,whole,readView,view,atRoot,descend,live,guard] at read
    exact congrArg some read

def handoff (t : Ticket) (s : Frame) (p : Place) (j : Nat) (out : Frame) (c : Nat) : Valuation :=
  fun i => if i = j then out c else direct t s p i

theorem afterReturn (grant : t.check id binder l w = some ())
    (path : layout ts ls p = some l) (typed : Valid ts ls s)
    (reply : Return plan saved out resumed)
    (loan : whole c p.root ∈ plan.loans) (posted : out c = some x)
    (unchanged : s p.root = resumed p.root) (via : t.raw.via = [j]) :
    let ρ := handoff t s p j out c
    ρ j = out c ∧ Realized t s p l w ρ := by
  have alive := unchanged.trans (returnedValue reply loan posted)
  refine ⟨by simp [handoff],realize grant path typed (by simp [occupied,alive]) ?_⟩
  simp only [via,List.mem_cons,List.not_mem_nil,or_false]
  rintro i (rfl|rfl) <;> simp [handoff,direct,alive,posted]

/-- The steps carried by a returned call inherit the callee's typing and
frame guarantee by deterministic replay of the independently checked body. -/
theorem reached {d : Env} {i : Nat} {f : Proc}
    (program : Sequence.Entire d) (lookup : d.lookup i = some f)
    (initial : Starts d.toWorld f s) (run : Steps d i f (d.code i) s out) :
    Final d i f s out := by
  obtain ⟨_,_,final,_⟩ := program.2.2 i f lookup s initial
  have same := final.steps.walked ordinary (Nat.le_refl _)
  cases Option.some.inj ((run.walked ordinary (Nat.le_refl _)).symm.trans same)
  exact final

theorem continuation {d : Env} {i : Nat} {f child : Proc}
    (program : Sequence.Entire d)
    (valid : Valid d.types f.slots saved)
    (target : d.lookup plan.id = some child)
    (ok : acceptsCall d i f child plan saved = true)
    (run : Steps d plan.id child (d.code plan.id) (arguments plan saved) out)
    (reply : Return plan saved out resumed) :
    Valid d.types f.slots resumed ∧
    Final d plan.id child (arguments plan saved) out ∧ forecast d plan saved = some resumed := by
  obtain ⟨_,bindings,protect,forms,entry⟩ := prepared valid ok
  have final := reached program target entry run
  obtain ⟨_,typed,_,other⟩ :=
    respond bindings valid protect final.typed (final.returns.reindex forms)
  cases Option.some.inj ((other.orders _ (.refl _)).symm.trans (reply.orders _ (.refl _)))
  exact ⟨typed,final,predicted target final reply⟩

end Makoto.S1.Loans.Nested.Borrow.Lengths
