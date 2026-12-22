import BorrowSequenceCore
import AggregateRows

/-! Every non-intrinsic declaration must occur at its actual ordinal.
    Verify the parameter list and every local type. The public theorem
    quantifies over source typing and occupancy, without admission tests. -/
namespace Makoto.S1.Aggregate
open Loans Loans.Nested Loans.Nested.Borrow
set_option autoImplicit false
set_option maxHeartbeats 5000000

abbrev Graph := Sequence.Graph
def params (f : Schema.Func) := f.params.map Schema.Param.localId

structure Input (p : Schema.Program) (f : Schema.Func) (s : Frame) : Prop where
  typed : Valid p.types f.locals s
  occupied : ∀ i ∈ params f, ∃ v, s i = some v
  vacant : ∀ i, i ∉ params f → s i = none

abbrev Linked (f : Schema.Func) (q : Proc) :=
  q.parameters = params f ∧ q.positive = [] ∧
  q.slots.map Schema.LocalDecl.ty = f.locals.map Schema.LocalDecl.ty

def present (p : Schema.Program) (g : Graph) (i : Nat) :=
  if i < 5 then true else
  match p.fns[i]?,(g.env id).lookup i with
  | some f,some q => decide (Linked f q)
  | _,_ => false

def entry (p : Schema.Program) :=
  match p.entry with
  | some i => decide (5 ≤ i) && (p.fns[i]?).any fun (f : Schema.Func) =>
    f.params.isEmpty && f.name.modName == "main" && f.name.name == "main"
  | none => false

def complete (p : Schema.Program) (g : Graph) :=
  entry p && (List.range p.fns.length).all (present p g)

def Procedures (p : Schema.Program) (g : Graph) :=
  ∀ i, 5 ≤ i → ∀ f, p.fns[i]? = some f →
    ∃ q, (g.env id).lookup i = some q ∧ Linked f q ∧
      ∀ s, Input p f s → Sequence.Conclusion (g.env id) i q s

def Main (p : Schema.Program) (g : Graph) :=
  ∃ i f q, p.entry = some i ∧ p.fns[i]? = some f ∧
    f.name.modName = "main" ∧ f.name.name = "main" ∧
    (g.env id).lookup i = some q ∧ Sequence.Conclusion (g.env id) i q (fun _ => none)

variable {p : Schema.Program} {g : Graph} {f : Schema.Func} {q : Proc} {s : Frame}

theorem starts (seen : Sequence.graph p = some g) (eq : Linked f q)
    (ok : Input p f s) : Starts (g.env id).toWorld q s := by
  have same : (g.env id).types = p.types := by
    simp only [Sequence.graph,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at seen
    obtain ⟨_,_,_,_,rfl⟩ := seen
    rfl
  refine ⟨?_,eq.1.symm ▸ ok.occupied,eq.1.symm ▸ ok.vacant,by simp [eq.2.1]⟩
  intro i ty v slot val
  rw [show (g.env id).toWorld.types = p.types from same]
  apply ok.typed i ty v _ val
  have localEq : localTy q.slots i = localTy f.locals i := by
    rw [← slotTypes q.slots,← slotTypes f.locals,eq.2.2]
  exact localEq.symm.trans slot

theorem procedures (seen : Sequence.graph p = some g) (covered : complete p g = true)
    (good : Sequence.Entire (g.env id)) : Procedures p g := by
  intro i ge f found
  have bound : i < p.fns.length := List.getElem?_eq_some_iff.mp found |>.choose
  have yes := List.all_eq_true.mp (Bool.and_eq_true_iff.mp covered).2 i (List.mem_range.mpr bound)
  rw [present,if_neg (Nat.not_lt.mpr ge),found] at yes
  cases lookup : (g.env id).lookup i with
  | none => rw [lookup] at yes; contradiction
  | some q =>
    rw [lookup] at yes
    have link : Linked f q := of_decide_eq_true yes
    exact ⟨q,rfl,link,fun s ok => good.2.2 _ _ lookup s (starts seen link ok)⟩

theorem main (covered : complete p g = true) (good : Procedures p g) : Main p g := by
  have yes := (Bool.and_eq_true_iff.mp covered).1
  unfold entry at yes
  split at yes <;> try contradiction
  rename_i i ep
  cases lookup : p.fns[i]? with
  | none => simp [lookup] at yes
  | some f =>
    simp [lookup] at yes
    obtain ⟨q,read,_,all⟩ := good i yes.1 _ lookup
    refine ⟨i,f,q,ep,lookup,yes.2.1.2,yes.2.2,read,all _ ?_⟩
    exact ⟨by simp [Valid],by simp [params,yes.2.1.1],fun _ _ => rfl⟩

#print axioms procedures
#print axioms main
end Makoto.S1.Aggregate
