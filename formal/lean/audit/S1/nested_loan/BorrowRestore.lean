import BorrowBind

/-! Propagate ownership across a call, even when the caller is itself
a callee with outstanding loans. Formal descriptions use only the local
number and mode. Places remain those of the actual call. -/
namespace Makoto.S1.Loans.Nested.Borrow
set_option maxHeartbeats 3000000

def matchesFormals (loans formals : List Loan) :=
  loans.all fun l => formals.any fun f => f.formal == l.formal && f.exclusive == l.exclusive

def protects (formals : List Loan) (p : Mixed.Plan) :=
  formals.all fun f => !p.moved f.formal &&
    (f.exclusive || p.loans.all (fun l => !l.exclusive || f.formal != l.place.root))

variable {g : Context} {p : Mixed.Plan} {fs ls args : List Loan} {s t u entry out base : Frame}

theorem Returns.trans (h : Returns fs s t) (k : Returns fs t u) : Returns fs s u := by
  constructor
  · intro l mem x seen
    obtain ⟨_,middle,first⟩ := h.shape _ mem x seen
    obtain ⟨_,last,second⟩ := k.shape _ mem _ middle
    exact ⟨_,last,sizes first second⟩
  exact fun l mem ex => (k.shared l mem ex).trans (h.shared l mem ex)

theorem Returns.reindex (h : Returns fs s t) (ok : matchesFormals ls fs = true) : Returns ls s t := by
  have matched (l) (mem : l ∈ ls) : ∃ f ∈ fs, f.formal = l.formal ∧ f.exclusive = l.exclusive := by
    obtain ⟨f,hf,eq⟩ := List.any_eq_true.mp (List.all_eq_true.mp ok l mem)
    exact ⟨f,hf,by simpa using eq⟩
  constructor
  · intro l mem
    obtain ⟨f,hf,eq,_⟩ := matched l mem
    rw [←eq]
    exact h.shape _ hf
  · intro l mem ex
    obtain ⟨f,hf,eq,same⟩ := matched l mem
    rw [←eq]
    exact h.shared _ hf (same.trans ex)

theorem restoreShape (h : Pending args base entry out s ls) (done : restore out ls s = some t) :
    ∀ i x, s i = some x → ∃ y, t i = some y ∧ SameSize x y := by
  induction ls generalizing s with
  | nil =>
    cases done
    exact fun _ _ h => ⟨_,h,unchanged⟩
  | cons a ls ih =>
    have inp := h.valid a List.mem_cons_self
    cases ex : a.exclusive with
    | false =>
      have act : Action out s a s := .skip ex
      exact ih (h.tail act) ((act.restore _).symm.trans done)
    | true =>
      obtain ⟨_,seen,src⟩ := inp.read
      obtain ⟨_,_,bound,posted,live,size⟩ := inp.reply ex
      cases src.symm.trans bound
      obtain ⟨q,_,focus,_,shown⟩ := focus_of_read inp.supported seen
      obtain ⟨z,conv,same⟩ := shown.materialize size
      obtain ⟨r,slot,found⟩ := focus.source
      have act : Action out s a (replace s a q z) :=
        .edit ex focus posted conv (found.transferWidth same) (conv.live ‹_› live)
      have tail := ih (h.tail act) ((act.restore _).symm.trans done)
      intro i x initial
      by_cases eq : i = a.place.root
      · subst i
        cases slot.symm.trans initial
        obtain ⟨y,last,sz⟩ := tail a.place.root (q.put r z) (by simp [replace,setSlot,slot])
        exact ⟨_,last,sizes (whole found same) sz⟩
      exact tail _ _ ((slot_frame _ _ eq).trans initial)

theorem outer (h : Checked g p s) (guarded : protects fs p = true)
    (answers : Replies p.loans (arguments p s) out)
    (done : Completed p s (Mixed.caller s p) (arguments p s) out .unit t) :
    Returns fs s t := by
  have keep (l) (mem : l ∈ fs) := Bool.and_eq_true_iff.mp (List.all_eq_true.mp guarded l mem)
  have saved (l) (mem : l ∈ fs) : Mixed.caller s p l.formal = s l.formal := by
    have kept : p.moved l.formal = false := by simpa using (keep l mem).1
    simp [Mixed.caller,kept]
  obtain ⟨_,_,_,snap⟩ := Mixed.prepared h.bindings.1
  constructor
  · intro l mem x present
    exact restoreShape (pending snap answers) done.actions.restores l.formal _ ((saved l mem).trans present)
  · intro l mem ex
    refine (restore_frame done.actions.restores ?_).trans (saved _ mem)
    intro a ha yes
    have roots := (keep l mem).2
    rw [ex,Bool.false_or] at roots
    simpa [yes] using List.all_eq_true.mp roots a ha

structure Return (p : Mixed.Plan) (s out t : Frame) : Prop where
  completed : Completed p s (Mixed.caller s p) (arguments p s) out .unit t
  same : t = Mixed.result p t .unit
  transfers : ∀ i j, (i,.move j) ∈ p.values →
    ∃ x, s j = some x ∧ arguments p s i = some x ∧ t j = none
  orders : ∀ gs, p.loans.Perm gs →
    Mixed.finish {p with loans := gs} (Mixed.caller s p) out .unit = some t

theorem respond (h : Checked g p s) (valid : g.valid s) (guarded : protects fs p = true)
    (post : Valid g.types g.callee out)
    (kept : Returns p.loans (arguments p s) out) :
    ∃ t, g.valid t ∧ Returns fs s t ∧ Return p s out t := by
  obtain ⟨answers,types⟩ := h.replies post kept
  have noResult (i ty) (dst : p.dst = some i) (_ : localTy g.caller i = some ty) :
      Typed g.types ty .unit := by rw [h.dst] at dst; contradiction
  obtain ⟨_,t,done,ok,_⟩ := typedFinish h.bindings.1 answers valid types noResult
  have same : t = Mixed.result p t .unit := by simp [Mixed.result,h.dst]
  refine ⟨t,ok,outer h guarded answers done,done,same,?_,fun gs perm => ?_⟩
  · intro i j m
    obtain ⟨x,read,put,_⟩ := h.bindings.2.transfer m
    have moved : p.moved j = true := List.any_eq_true.mpr ⟨_,m,by simp [Mixed.moving]⟩
    have transferred := done.moves _ moved (by rw [h.dst]; nofun)
    rw [← same] at transferred
    exact ⟨_,read,put,transferred⟩
  · exact (done.orders gs perm).trans (congrArg some same.symm)

end Makoto.S1.Loans.Nested.Borrow
