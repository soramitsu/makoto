import DataCertRun

/-! A replay that the kernel of Lean can evaluate. The replay of the audited
    checker sorts the columns with a function that the kernel cannot unfold.
    Here a structural sort takes its place. `sameRows` proves that both ways give
    the same matrices. -/
namespace Makoto.S1.Raw.Full.Goal.Cert
open Schema NativeProof
open NativeProof.RawGround (Raw)
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

variable [Meaning]

abbrev Slots := StorageColumns.Entries

def place (e : Nat × Nat) : Slots → Slots
  | [] => [e]
  | x::xs => if e.1 ≤ x.1 then e::x::xs else x :: place e xs

def order : Slots → Slots
  | [] => []
  | x::xs => place x (order xs)

theorem placed (e : Nat × Nat) (xs : Slots) : (place e xs).Perm (e::xs) := by
  induction xs with
  | nil => exact .refl _
  | cons x xs ih =>
    unfold place
    split
    · exact .refl _
    · exact (ih.cons x).trans (.swap e x xs)

theorem ordered (xs : Slots) : (order xs).Perm xs := by
  induction xs with
  | nil => exact .refl _
  | cons x xs ih => exact (placed x _).trans (ih.cons x)

theorem increasing (xs : Slots) : (order xs).Pairwise fun x y => x.1 ≤ y.1 := by
  induction xs with
  | nil => exact .nil
  | cons e xs ih =>
    simp only [order]
    generalize order xs = ys at ih
    induction ys with
    | nil => simp [place]
    | cons y ys more =>
      obtain ⟨head,tail⟩ := List.pairwise_cons.mp ih
      unfold place
      split
      · rename_i low
        refine List.pairwise_cons.mpr ⟨fun z inside => ?_,ih⟩
        rcases List.mem_cons.mp inside with rfl | inside
        · exact low
        · exact Nat.le_trans low (head z inside)
      · rename_i high
        refine List.pairwise_cons.mpr ⟨fun z inside => ?_,more tail⟩
        rcases List.mem_cons.mp ((placed e ys).mem_iff.mp inside) with rfl | inside
        · omega
        · exact head z inside

/-- The columns of the variables in use, when no variable occurs twice. -/
def quickColumns (used : List Nat) : Option (List Nat) :=
  if used.Nodup then some ((order (used.zipIdx 1)).map (·.2)) else none

theorem sameColumns {used cols : List Nat} (h : quickColumns used = some cols) :
    StorageColumns.columns (used.zipIdx 1) = cols := by
  unfold quickColumns at h
  split at h <;> cases h
  rename_i distinct
  have same : (used.zipIdx 1).mergeSort (fun x y => x.1 ≤ y.1) = order (used.zipIdx 1) := by
    refine List.Perm.eq_of_pairwise (le := fun x y => x.1 ≤ y.1) ?_ ?_ (increasing _)
      ((List.mergeSort_perm _ _).trans (ordered _).symm)
    · rintro ⟨a,i⟩ ⟨b,j⟩ first second low high
      have first := List.mk_mem_zipIdx_iff_le_and_getElem?_sub.mp ((List.mergeSort_perm _ _).mem_iff.mp first)
      have second := List.mk_mem_zipIdx_iff_le_and_getElem?_sub.mp ((ordered _).mem_iff.mp second)
      simp only at low high
      obtain rfl : a = b := by omega
      have low := (List.getElem?_eq_some_iff.mp first.2).1
      have := (List.getElem?_inj low distinct).mp (first.2.trans second.2.symm)
      simp only [Prod.mk.injEq,true_and]
      omega
    · have := List.pairwise_mergeSort (le := fun (x y : Nat × Nat) => decide (x.1 ≤ y.1))
        (fun a b c h g => by simp only [decide_eq_true_eq] at *; omega)
        (fun a b => by simp only [Bool.or_eq_true,decide_eq_true_eq]; omega) (used.zipIdx 1)
      exact this.imp fun h => of_decide_eq_true h
  simp [StorageColumns.columns,StorageColumns.storedOrder,same]

/-- The matrices of a question, on the way of the checker. -/
def quickRows (q : Question) (depth : Nat) (hints : Scheduler.Hints) (fuel : Nat) : Option (Nat × Branches) := do
  let n := q.decls.length
  let cap := MixedDeclarations.maxVars
  let bound ← MixedDeclarations.initialize q.decls q.premises.length
  if MixedVisitLimits.eligible q.claim q.premises then
    let claim ← MixedParser.formula depth bound q.claim
    let ps ← MixedGoal.parsePremises depth bound q.premises
    let (mid,i) ← MixedScalar.run bound cap claim.val (BinderTrace.initial n cap)
    let (out,rs) ← MixedGoal.premises bound cap ps mid
    let cols ← quickColumns out.used
    match Scheduler.lower (StructuralProjection.graphMap Prefix.rowOf out.arena.nodes) (.accepted i)
      (MixedGoal.hypotheses (fun _ => True) rs) (out.lengths.map (fun j => (j,0))) .disabled hints (min n cap) fuel cols with
    | .complete rows => return (cols.length,rows)
    | _ => none
  else none

theorem sameRows {q : Question} {depth fuel : Nat} {hints : Scheduler.Hints} {r : Nat × Branches}
    (h : quickRows q depth hints fuel = some r) :
    MixedGoal.prepareSource q.decls q.claim q.premises depth .disabled hints fuel = some r := by
  simp only [quickRows,bind,Option.bind_eq_some_iff] at h
  obtain ⟨bound,built,h⟩ := h
  split at h <;> try contradiction
  rename_i eligible
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨claim,read,ps,reads,⟨mid,i⟩,ran,⟨out,rs⟩,scanned,cols,columns,h⟩ := h
  have columns := sameColumns columns
  split at h <;> cases h
  rename_i rows done
  simp only [MixedGoal.prepareSource,MixedGoal.fromRaw,MixedGoal.translate,bind,built,eligible,if_true,read,reads,ran,
    scanned,SparseGoal.projectedColumns,SparseGoal.slots,columns,done,Option.bind_some]
  rfl

/-- A certificate with the selector `direct`. -/
def direct (e : EvidenceReplay.Expected) (ws : List EvidenceReplay.Weights) : EvidenceReplay.Cert :=
  ⟨e,.direct,[],[],[],ws,false⟩

/-- A replay in three parts: the bytes spell the certificate, the question
    gives these matrices, and the checker returns true on each of them. -/
theorem replays {k : DirectAffineGoal.Kernel} {c : Certificate} {q : Question} {ws : List EvidenceReplay.Weights}
    {ms : List EvidenceReplay.Matrix} (encoded : EvidenceWire.canonical (direct c.expected ws) = some c.bytes)
    (base : c.expected.base.length = 32) (goal : c.expected.goal.length = 32)
    (rows : ((quickRows q c.depth c.hints c.fuel).bind fun x => MixedReceipt.pack x.1 x.2) = some ms)
    (some' : ms ≠ []) (count : ms.length = ws.length)
    (calls : ∀ m w, (m,w) ∈ ms.zip ws → MixedReceipt.invoke k c.kernelFuel m w = true) : c.replay k q = some () := by
  obtain ⟨⟨w,rs⟩,made,packed⟩ := Option.bind_eq_some_iff.mp rows
  have same := sameRows made
  have read := EvidenceRoundtrip.read_canonical (direct c.expected ws) c.bytes base goal encoded
  have short : c.bytes.length ≤ EvidenceSource.byteLimit := by
    have encoded := encoded
    simp only [EvidenceWire.canonical,bind,Option.bind_eq_some_iff] at encoded
    obtain ⟨_,_,_,short,eq⟩ := encoded
    rw [← Option.some.inj eq]
    by_cases h : (EvidenceWire.render (direct c.expected ws)).length ≤ EvidenceSource.byteLimit
    · exact h
    · simp [guard,h] at short
  have fields : EvidenceSource.identityFields.all (EvidenceReplay.matchesField (direct c.expected ws).toExpected c.expected) = true := by
    simp [EvidenceSource.identityFields,EvidenceReplay.matchesField,direct]
  have every : (ms.zip ws).all (fun (m,w) => MixedReceipt.invoke k c.kernelFuel m w) = true :=
    List.all_eq_true.mpr fun (m,w) inside => calls m w inside
  have all : MixedReceipt.replayPrepared (some (w,rs)) k c.kernelFuel EvidenceRead.read c.expected c.bytes = some () := by
    unfold MixedReceipt.replayPrepared EvidenceReplay.accept
    simp only [read,encoded,fields,bind,Option.bind_some,guard,short,if_true,pure,beq_self_eq_true]
    change (MixedReceipt.pack w rs).bind _ = _
    simp only at packed
    simp [packed,some',count,every,direct]
  unfold Certificate.replay MixedReceipt.replaySource
  rw [same]
  exact all

/-- The replay on the question of an obligation covers the obligation. -/
theorem covered {k : DirectAffineGoal.Kernel} {c : Certificate} {g : Obligation} {q : Question}
    (made : question c.ids c.keep c.depth g = some q) (ok : c.replay k q = some ()) : c.covers k g = true := by
  unfold Certificate.covers
  rw [made]
  exact decide_eq_true ok

/-! A list of questions with their matrices and weights. The digests of a
    release stay open: they are data of the certificate and no part of the
    arithmetic. -/

structure Item where
  question : Question
  /-- The name and the digest of the goal. -/
  name : String
  goal : Bytes
  weights : List EvidenceReplay.Weights
  matrices : List EvidenceReplay.Matrix

variable {k : DirectAffineGoal.Kernel} {ids : Nat → Nat} {base : Bytes}

def Item.expected (base : Bytes) (x : Item) : EvidenceReplay.Expected := ⟨"makoto-linear/3",base,x.name,x.goal⟩
def Item.certificate (ids : Nat → Nat) (base : Bytes) (x : Item) (bytes : Bytes) : Certificate :=
  {ids := ids, kernelFuel := 16384, expected := x.expected base, bytes := bytes}

/-- What does not depend on the release: the question gives the matrices, and
    the checker returns true on each of them. -/
structure Item.Good (k : DirectAffineGoal.Kernel) (x : Item) : Prop where
  width : x.goal.length = 32
  rows : ((quickRows x.question 32 ⟨fun _ => false,fun _ _ => false,fun _ => false⟩ 256).bind
    fun y => MixedReceipt.pack y.1 y.2) = some x.matrices
  some' : x.matrices ≠ []
  count : x.matrices.length = x.weights.length
  calls : ∀ y ∈ x.matrices.zip x.weights, MixedReceipt.invoke k 16384 y.1 y.2 = true

/-- The files of a release, in order. Each one spells the certificate with the
    identity and the weights of its item. -/
def Released (base : Bytes) (items : List Item) (files : List Bytes) : Prop :=
  base.length = 32 ∧ files.map some = items.map fun x => EvidenceWire.canonical (direct (x.expected base) x.weights)

def certificates (ids : Nat → Nat) (base : Bytes) (items : List Item) (files : List Bytes) : List Certificate :=
  List.zipWith (Item.certificate ids base) items files

/-- A release covers the obligations whose questions are those of its items. -/
theorem releaseCovers {items : List Item} {files : List Bytes} {gs : List Obligation} (released : Released base items files)
    (good : ∀ x ∈ items, x.Good k)
    (asked : gs.map (question ids (fun _ => true) 32) = items.map fun x => some x.question) :
    coversAll k (certificates ids base items files) gs = true := by
  obtain ⟨wide,spelled⟩ := released
  induction items generalizing files gs with
  | nil =>
    cases files with
    | cons => cases spelled
    | nil => cases gs with
      | cons => cases asked
      | nil => rfl
  | cons x items ih =>
    cases files with
    | nil => cases spelled
    | cons file files => cases gs with
      | nil => cases asked
      | cons g gs =>
        simp only [List.map_cons,List.cons.injEq] at spelled asked
        have fine := good x (.head _)
        simp only [certificates,List.zipWith_cons_cons,coversAll,Bool.and_eq_true]
        refine ⟨covered (q := x.question) asked.1 (replays (ws := x.weights) spelled.1.symm wide fine.width fine.rows fine.some'
          fine.count fun m w inside => fine.calls (m,w) inside),ih (fun y inside => good y (.tail _ inside)) asked.2 spelled.2⟩

/-- Leave the comparison of both sides to the kernel. -/
elab "evaluate" : tactic => do
  let g ← Lean.Elab.Tactic.getMainGoal
  let some (t,a,_) := (← g.getType).eq? | throwError "an equation is expected"
  g.assign (Lean.mkApp2 (.const ``Eq.refl [← Lean.Meta.getLevel t]) t a)

#print axioms replays
#print axioms releaseCovers
end Makoto.S1.Raw.Full.Goal.Cert
