import CounterHeap

/-! Use the structural graph comparison of LoanRecognizeInterface.
    Independently check the links back to the original procedure ordinals,
    local types, parameter slots and positive slice preconditions. -/
namespace Makoto.S1.Counter
open Loans Loans.Nested Loans.Nested.Borrow
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

local instance : DecidableEq Value := fun x y =>
  decidable_of_iff (x.same y = true) (Value.same_iff x y)

deriving instance DecidableEq for Schema.Span
deriving instance DecidableEq for Schema.QName
deriving instance DecidableEq for Schema.FieldDef
deriving instance DecidableEq for Schema.StructDef
deriving instance DecidableEq for Schema.LocalOrigin
deriving instance DecidableEq for Schema.LocalDecl
deriving instance DecidableEq for Proj
deriving instance DecidableEq for Place
deriving instance DecidableEq for Operand
deriving instance DecidableEq for Unary
deriving instance DecidableEq for Rvalue
deriving instance DecidableEq for Local
deriving instance DecidableEq for Loans.Loan
deriving instance DecidableEq for Mixed.Plan
deriving instance DecidableEq for Proc
deriving instance DecidableEq for Sequence.Block

def sameTypes : Table → Bool
  | [.Struct rows,.Struct pairs] =>
    decide (rows = Example.rows ∧ pairs = Example.pairs)
  | _ => false

theorem sameTypes_iff (xs : Table) : sameTypes xs = true ↔ xs = Example.types := by
  constructor
  · intro h
    unfold sameTypes at h
    split at h
    · simp only [decide_eq_true_eq] at h
      rw [h.1,h.2]
      rfl
    · contradiction
  · rintro rfl
    unfold Example.types
    simp [sameTypes]

def sameGraph : Option Sequence.Graph → Bool
  | none => false
  | some g => sameTypes g.types && decide (g.entries = (Sequence.Demo.series 1).entries ∧
      g.entry = some 9)

theorem sameGraph_iff (x : Option Sequence.Graph) :
    sameGraph x = true ↔ x = some (Sequence.Demo.series 1) := by
  cases x with
  | none => simp [sameGraph]
  | some g =>
    rcases g with ⟨types,entries,entry⟩
    simp [sameGraph,sameTypes_iff,Sequence.Demo.series]


def project (p : Schema.Program) := {p with fns := p.fns.take 9 ++ p.fns.drop 11,entry := some 9}
def slotOf (i : Nat) := if i = 11 then 9 else i
def positions := [5,6,7,8,11]
def environment := Sequence.Demo.good

abbrev Signature (raw : Schema.Func) (q : Proc) :=
  q.parameters = raw.params.map Schema.Param.localId ∧
  q.slots.map Schema.LocalDecl.ty = raw.locals.map Schema.LocalDecl.ty ∧
  raw.requires.mapM Borrow.positive = some q.positive ∧
  q.formals = raw.params.filterMap formal

def record (p : Schema.Program) (i : Nat) :=
  match p.fns[i]?,environment.lookup (slotOf i) with
  | some f,some q => decide (Signature f q)
  | _,_ => false

def linkedGraph (p : Schema.Program) :=
  sameGraph (Sequence.graph (project p)) && positions.all (record p)

structure Inputs (p : Schema.Program) (f : Schema.Func) (s : Frame) : Prop where
  valid : Valid p.types f.locals s
  live : ∀ i ∈ f.params.map Schema.Param.localId, ∃ v, s i = some v
  vacant : ∀ i, i ∉ f.params.map Schema.Param.localId → s i = none
  requires : ∀ js, f.requires.mapM Borrow.positive = some js →
    ∀ j ∈ js, ∃ x xs, s j = some (.array (x::xs))

def Borrowers (p : Schema.Program) :=
  ∀ i ∈ positions, ∃ f q, p.fns[i]? = some f ∧ environment.lookup (slotOf i) = some q ∧
    Signature f q ∧ ∀ s, Inputs p f s → Sequence.Conclusion environment (slotOf i) q s

variable {p : Schema.Program}

theorem borrowers (ok : linkedGraph p = true) :
    Sequence.graph (project p) = some (Sequence.Demo.series 1) ∧
    Sequence.Entire environment ∧ Observation.Progress (Sequence.program environment) ∧
    Borrowers p := by
  obtain ⟨seen,rows⟩ := Bool.and_eq_true_iff.mp ok
  have read := (sameGraph_iff _).mp seen
  have good : Sequence.Entire environment := Sequence.entire Sequence.Demo.covered
  refine ⟨read,good,Observation.progress good.2.1,?_⟩
  have types : p.types = environment.types := by
    simp only [Sequence.graph,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at read
    obtain ⟨_,_,_,_,eq⟩ := read
    exact congrArg Sequence.Graph.types eq
  intro i mem
  have row := List.all_eq_true.mp rows i mem
  unfold record at row
  split at row <;> try contradiction
  rename_i f q found lookup
  obtain ⟨params,slots,required,loans⟩ := of_decide_eq_true row
  refine ⟨f,q,found,lookup,⟨params,slots,required,loans⟩,?_⟩
  intro s init
  apply good.2.2 _ _ lookup
  refine ⟨?_,params.symm ▸ init.live,params.symm ▸ init.vacant,init.requires _ required⟩
  intro j ty v localOk occupied
  rw [show environment.toWorld.types = p.types from types.symm]
  apply init.valid j ty v _ occupied
  rwa [← slotTypes f.locals,← slots,slotTypes]

theorem entryPoint :
    ∃ q, environment.lookup 9 = some q ∧ Sequence.Conclusion environment 9 q (fun _ => none) := by
  refine ⟨Sequence.Demo.header Example.main,rfl,?_⟩
  apply (Sequence.entire Sequence.Demo.covered).2.2 _ _ rfl
  exact ⟨by simp [Valid],by simp [Sequence.Demo.header,Example.main],fun _ _ => rfl,
    by simp [Sequence.Demo.header,Example.main]⟩

#print axioms borrowers
#print axioms entryPoint
end Makoto.S1.Counter
