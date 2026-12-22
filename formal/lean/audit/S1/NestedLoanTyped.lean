import NestedLoanFinish

/-! Source and destination types for the reference arguments come from
the caller's and callee's local tables. These hypotheses can be proved
by inspecting a decoded call. They are not assumptions about the result
of writing anything back into the caller. -/
namespace Makoto.S1.Loans.Nested

abbrev Locals := List Schema.LocalDecl

def localTy (slots : Locals) (i : Nat) : Option Schema.Ty :=
  (slots[i]?).map Schema.LocalDecl.ty

structure Context where
  types : Table
  caller : Locals
  callee : Locals

def Context.ref (g : Context) (l : Loan) :=
  ∃ src referent formal, localTy g.caller l.place.root = some src ∧
    Projects g.types src l.place.path referent ∧
    Formal l.asSlice referent formal ∧ localTy g.callee l.formal = some formal

/-- Empty locals are allowed. Every present value in a declared caller
slot must have its declared type. -/
def Context.valid (g : Context) (s : Frame) :=
  ∀ i t x, localTy g.caller i = some t → s i = some x → Typed g.types t x

def Context.argument (g : Context) (l : Loan) (f : Frame) :=
  ∀ t x, localTy g.callee l.formal = some t → f l.formal = some x → Typed g.types t x

def Context.answers (g : Context) (ls : List Loan) (out : Frame) :=
  ∀ l ∈ ls, g.ref l ∧ (l.exclusive = true → g.argument l out)

variable {g : Context} {s t base out entry : Frame} {l : Loan} {ls : List Loan}
  {p : Mixed.Plan} {v : Value}

theorem Input.typed (h : Input entry out s l) (ref : g.ref l) (valid : g.valid s) :
    g.argument l entry := by
  obtain ⟨src,referent,formal,root,proj,mode,param⟩ := ref
  obtain ⟨x,seen,initial⟩ := h.read
  obtain ⟨_,_,focus,_,exposed⟩ := focus_of_read h.supported seen
  obtain ⟨r,slot,found⟩ := focus.source
  intro ty y expected actual
  cases param.symm.trans expected
  cases initial.symm.trans actual
  exact mode.input (proj.image focus.linked found (valid _ _ _ root slot)).1 exposed

theorem Action.typed (act : Action out s l t) (valid : g.valid s)
    (ref : g.ref l) (posted : l.exclusive = true → g.argument l out) : g.valid t := by
  cases act with
  | skip => exact valid
  | edit ex focus returned conv size _ =>
    obtain ⟨src,referent,formal,root,proj,mode,param⟩ := ref
    obtain ⟨r,slot,found⟩ := focus.source
    obtain ⟨before,after⟩ := proj.image focus.linked found (valid _ _ _ root slot)
    have good := after _ size (mode.output before (posted ex _ _ param returned) conv)
    intro i ty x loc seen
    by_cases eq : i = l.place.root
    · subst i
      cases root.symm.trans loc
      simp [replace,setSlot,slot] at seen
      exact seen ▸ good
    · unfold replace at seen
      rw [slot_frame _ _ eq] at seen
      exact valid i ty x loc seen

theorem Walk.typed (path : Walk out s ls t) (valid : g.valid s)
    (posted : g.answers ls out) : g.valid t := by
  induction path with
  | nil => exact valid
  | cons act _ ih =>
    obtain ⟨ref,reply⟩ := posted _ List.mem_cons_self
    exact ih (act.typed valid ref reply) fun l mem => posted l (List.mem_cons_of_mem _ mem)

theorem typedFinish (prepared : Mixed.prepare s p = some (base,entry))
    (answers : Replies p.loans entry out) (valid : g.valid s)
    (types : g.answers p.loans out)
    (result : ∀ i ty, p.dst = some i → localTy g.caller i = some ty → Typed g.types ty v) :
    (∀ l ∈ p.loans, g.argument l entry) ∧
      ∃ t, Completed p s base entry out v t ∧ g.valid t ∧ g.valid (Mixed.result p t v) := by
  have saved : g.valid base := by
    intro i ty x loc seen
    rw [Mixed.consumed prepared] at seen
    split at seen
    · contradiction
    · exact valid i ty x loc seen
  obtain ⟨_,_,_,snap⟩ := Mixed.prepared prepared
  have ready := pending snap answers
  obtain ⟨t,done⟩ := finish prepared answers v
  have ok := done.actions.typed saved types
  refine ⟨fun l mem => (ready.valid l mem).typed (types l mem).1 saved,t,done,ok,?_⟩
  intro i ty x loc present
  cases dst : p.dst with
  | none => exact ok _ _ _ loc (by simpa [Mixed.result,dst] using present)
  | some j =>
    by_cases same : i = j
    · subst j
      simp [Mixed.result,dst,setSlot] at present
      exact present ▸ result i ty dst loc
    · exact ok _ _ _ loc (by simpa [Mixed.result,dst,setSlot,same] using present)

end Makoto.S1.Loans.Nested
