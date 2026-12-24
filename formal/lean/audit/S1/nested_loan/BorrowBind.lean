import BorrowLocals

/-! Reconstruct the expected formal frame by random access to the initial
operands. Compare this to the actual staging order, including moves. -/
namespace Makoto.S1.Loans.Nested.Borrow
set_option maxHeartbeats 3000000

def valueOK (g : Context) (s : Frame) (b : Nat × Operand) :=
  match localTy g.callee b.1 with
  | none => false
  | some a => source g.caller a b.2 && (operand s b.2).isSome

def targets (g : Context) (p : Mixed.Plan) (s : Frame) :=
  p.supplied.isEmpty && p.dst.isNone && p.check s &&
  p.values.all (valueOK g s) && p.loans.all (reference g) &&
  pairs (Mixed.caller s p) p.loans && stable p.loans &&
  p.loans.all (fun l => (read (Mixed.caller s p) l).isSome)

def arguments (p : Mixed.Plan) (s : Frame) : Frame := fun i =>
  match p.loans.find? (fun l => l.formal == i) with
  | some l => read (Mixed.caller s p) l
  | none => do
    let b ← p.values.find? (fun b => b.1 == i)
    return (← operand s b.2).1

structure Checked (g : Context) (p : Mixed.Plan) (s : Frame) : Prop where
  supplied : p.supplied = []
  dst : p.dst = none
  ready : Mixed.Ready s p
  refs : ∀ l ∈ p.loans, g.ref l
  values : ∀ b ∈ p.values, ∃ ty, localTy g.callee b.1 = some ty ∧ source g.caller ty b.2 = true

variable {g : Context} {p : Mixed.Plan} {s entry out : Frame} {l : Loan}

theorem checked (h : targets g p s = true) : Checked g p s := by
  simp only [targets,Bool.and_eq_true,List.isEmpty_iff,Option.isNone_iff_eq_none,
    List.all_eq_true,Option.isSome_iff_exists] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨supplied,dst⟩,base⟩,vals⟩,refs⟩,pairs⟩,st⟩,reads⟩ := h
  refine ⟨supplied,dst,⟨base,?_,pairs,st,reads⟩,fun l mem => checkedRef (refs _ mem),?_⟩
  · intro b mem
    have ok := vals _ mem
    unfold valueOK at ok
    split at ok
    · contradiction
    obtain ⟨⟨x,t⟩,read⟩ := Option.isSome_iff_exists.mp (Bool.and_eq_true_iff.mp ok).2
    exact ⟨x,t,read⟩
  · intro b mem
    have ok := vals _ mem
    unfold valueOK at ok
    split at ok
    · contradiction
    exact ⟨_,‹_›,(Bool.and_eq_true_iff.mp ok).1⟩

theorem Checked.unique (h : Checked g p s) (b : Mixed.Bound s p entry) :
    entry = arguments p s := by
  funext i
  unfold arguments
  cases found : p.loans.find? (fun l => l.formal == i) with
  | some l =>
    have eq : l.formal = i := by simpa using List.find?_some found
    obtain ⟨x,got,put⟩ := b.loans _ (List.mem_of_find?_eq_some found)
    simpa [got,eq] using put
  | none =>
    cases val : p.values.find? (fun v => v.1 == i) with
    | some v =>
      have eq : v.1 = i := by simpa using List.find?_some val
      obtain ⟨x,t,seen,put⟩ := b.values _ (List.mem_of_find?_eq_some val)
      simp [seen,← eq,put]
    | none =>
      apply b.untouched
      simp only [Mixed.Plan.formals,h.supplied,List.map_nil,List.append_nil,
        List.mem_append,List.mem_map]
      rintro (⟨l,mem,rfl⟩ | ⟨v,mem,rfl⟩)
      · simpa using List.find?_eq_none.mp found l mem
      · simpa using List.find?_eq_none.mp val v mem

theorem Checked.bindings (h : Checked g p s) :
    Mixed.prepare s p = some (Mixed.caller s p,arguments p s) ∧
    Mixed.Bound s p (arguments p s) := by
  obtain ⟨e,init,b⟩ := h.ready.prepare
  cases h.unique b
  exact ⟨init,b⟩

theorem Checked.typed (h : Checked g p s) (valid : g.valid s) :
    Valid g.types g.callee (arguments p s) := by
  have saved : g.valid (Mixed.caller s p) := by
    intro i ty x decl seen
    unfold Mixed.caller at seen
    split at seen
    · contradiction
    exact valid _ _ _ decl seen
  intro i ty x dst haveX
  unfold arguments at haveX
  cases found : p.loans.find? (fun l => l.formal == i) with
  | some l =>
    rw [found] at haveX
    have eq : l.formal = i := by simpa using List.find?_some found
    obtain ⟨a,b,t,src,path,form,decl⟩ := h.refs l (List.mem_of_find?_eq_some found)
    rw [eq] at decl
    cases decl.symm.trans dst
    obtain ⟨_,_,focus,_,exposed⟩ := focus_of_read (supported path) haveX
    obtain ⟨r,slot,atR⟩ := focus.source
    exact form.input (path.image focus.linked atR (saved _ _ _ src slot)).1 exposed
  | none =>
    rw [found] at haveX
    obtain ⟨v,val,rest⟩ := Option.bind_eq_some_iff.mp haveX
    have eq : v.1 = i := by simpa using List.find?_some val
    obtain ⟨_,decl,src⟩ := h.values _ (List.mem_of_find?_eq_some val)
    rw [eq] at decl
    cases decl.symm.trans dst
    obtain ⟨⟨y,t⟩,seen,result⟩ := Option.bind_eq_some_iff.mp rest
    cases result
    exact sourceTyped valid src seen

structure Returns (ls : List Loan) (entry out : Frame) : Prop where
  shape : ∀ l ∈ ls, ∀ x, entry l.formal = some x → ∃ y, out l.formal = some y ∧ SameSize x y
  shared : ∀ l ∈ ls, l.exclusive = false → out l.formal = entry l.formal

theorem Keeps.returns {ls : List Loan} (h : Keeps ls entry out) : Returns ls entry out :=
  ⟨fun _ _ => h.shape _,h.shared⟩

theorem Checked.replies (h : Checked g p s)
    (post : Valid g.types g.callee out) (kept : Returns p.loans (arguments p s) out) :
    Replies p.loans (arguments p s) out ∧ g.answers p.loans out := by
  refine ⟨?_,fun l mem => ⟨h.refs _ mem,fun _ ty x decl found => post _ ty x decl found⟩⟩
  intro l mem
  obtain ⟨_,_,_,_,path,_,decl⟩ := h.refs _ mem
  obtain ⟨x,_,initial⟩ := h.bindings.2.loans l mem
  obtain ⟨y,last,size⟩ := kept.shape l mem _ initial
  exact ⟨supported path,fun _ => ⟨_,_,initial,last,readable (post _ _ _ decl last),size⟩⟩

end Makoto.S1.Loans.Nested.Borrow
