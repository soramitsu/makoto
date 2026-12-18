import FlowModel

/-! Executable side conditions for the private word fragment. The table
check inspects every procedure, including those never called by entry.
Successful symbolic execution and validity of the emitted obligations
are separate requirements. -/
namespace Makoto.S1.Bridge.Total
open Emit

private def literalOK : Arg → Bool
  | .num k => decide (wf k)
  | _ => true

private def wordOK (f : Proc) : Arg → Bool
  | .reg i => kind f i == some false
  | .num k => decide (wf k)
  | .flag _ => false

private def isProc : Option Item → Bool
  | some (.proc _) => true
  | _ => false

private def register : Formula → Bool
  | .reg _ => true
  | _ => false

private def staticOK (ds : Table) (id : Nat) (f : Proc) : Stmt → Bool
  | .skip | .check .. => true
  | .put _ dst a => decide (f.arity ≤ dst) && kind f dst == argKind f a && literalOK a
  | .binary _ dst op a b => decide (f.arity ≤ dst) && kind f dst == some (outputKind op) &&
      wordOK f a && wordOK f b
  | .ret _ a => wordOK f a
  | .seq a b => staticOK ds id f a && staticOK ds id f b
  | .call _ dst j args => decide (f.arity ≤ dst) && decide (j < id) && isProc ds[j]? &&
      args.all (wordOK f)
  | .branch _ test a b => argKind f test == some true &&
      staticOK ds id f a && staticOK ds id f b
  | .loop _ h test _ rank b => argKind f test == some true && register rank &&
      staticOK ds id f h && staticOK ds id f b
  | .brk .. | .cont .. => false

private theorem static_spec (ds : Table) (id : Nat) (f : Proc) (cmd : Stmt) :
    staticOK ds id f cmd = true ↔ Static ds id f cmd := by
  have lit (a : Arg) : literalOK a = true ↔ Literal a := by
    cases a <;> simp [literalOK,Literal]
  have word (a : Arg) : wordOK f a = true ↔ WordArg f a := by
    cases a <;> simp [wordOK,WordArg]
  have reg (q : Formula) : register q = true ↔ ∃ i, q = .reg i := by
    cases q <;> simp [register]
  have proc (item : Option Item) : isProc item = true ↔ ∃ g, item = some (.proc g) := by
    rcases item with _ | (_|_|_) <;> simp [isProc]
  induction cmd <;> simp [staticOK,Static,Test,and_assoc, *]

-- Restrict register observations in an ensures clause to the argument
-- prefix. Both its definedness and its value then use the entry snapshot.
private def readsArgs (n : Nat) : Formula → Bool
  | .reg i => decide (i < n)
  | .result | .num _ => true
  | .binary _ a b | .both a b => readsArgs n a && readsArgs n b

private theorem argument_snapshot {f : Proc} {old s : State} {q : Formula}
    (v : Int) (same : Same f old s) (ok : readsArgs f.arity q) :
    (defined s (some v) q ↔ defined old (some v) q) ∧
    eval s (some v) q = eval old (some v) q := by
  induction q with
  | reg i =>
    have lt : i < f.arity := of_decide_eq_true ok
    simp [defined,eval,same i lt]
  | num | result => exact ⟨Iff.rfl,rfl⟩
  | binary _ _ _ left right | both _ _ left right =>
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨ld,le⟩ := left l
    obtain ⟨rd,re⟩ := right r
    simp only [defined,eval,ld,le,rd,re,iff_self,eq_self,and_self]

private theorem snapshot {f : Proc} (ok : f.ensures.all (readsArgs f.arity)) : Snapshot f := by
  intro old s v same valid
  refine ⟨valid.1,?_⟩
  intro q m
  obtain ⟨wd,eq⟩ := argument_snapshot v same (List.all_eq_true.mp ok q m)
  obtain ⟨live,h⟩ := valid.2 q m
  exact ⟨wd.mp live,eq.symm.trans h⟩

private def allowedAt (ds : Table) (id : Nat) : Bool :=
  match ds[id]? with
  | some (.proc f) =>
    decide (f.arity ≤ f.locals.length) &&
    (List.range f.arity).all (fun i => kind f i == some false) &&
    f.ensures.all (readsArgs f.arity) && staticOK ds id f f.body
  | some .entry | some .external => true
  | none => false

def allowed (ds : Table) : Bool := (List.range ds.length).all (allowedAt ds)

theorem allowed_proc {ds : Table} {id : Nat} {f : Proc} (h : allowed ds = true)
    (member : ds[id]? = some (.proc f)) :
    Static ds id f f.body ∧ (∀ i, i < f.arity → kind f i = some false) ∧ Snapshot f := by
  have lt := (List.getElem?_eq_some_iff.mp member).choose
  have here := List.all_eq_true.mp h id (List.mem_range.mpr lt)
  simp only [allowedAt,member,Bool.and_eq_true] at here
  obtain ⟨⟨⟨_,params⟩,postOK⟩,bodyOK⟩ := here
  exact ⟨(static_spec ds id f f.body).mp bodyOK,
    fun i hi => beq_iff_eq.mp (List.all_eq_true.mp params i (List.mem_range.mpr hi)),
    snapshot postOK⟩

theorem default_allowed : allowed (table {}) = true := by decide +kernel

theorem local_rejected :
    allowed [.proc {prev {} with ensures := [.binary .eq .result (.reg 1)]}] = false := by
  decide +kernel

theorem overwrite_rejected :
    allowed [.proc {prev {} with
      body := .seq (.binary 0 0 .sub (.reg 0) (.num 1)) (.ret 1 (.reg 0))}] = false := by
  decide +kernel

end Makoto.S1.Bridge.Total
