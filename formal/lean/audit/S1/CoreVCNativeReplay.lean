import CoreVCNative

/-! Kernel-reducible replay. The Rust correspondence uses a stable merge sort
for sparse columns. Its well-founded recursion need not reduce by reflexivity,
so prove equivalence to a structurally recursive stable insertion sort. The
visit bound is checked independently on the actual syntax before rewriting. -/
namespace Makoto.S1.CoreVC.Native
open NativeProof MixedGoal DirectAffineGoal StorageColumns BinderTrace
set_option autoImplicit false

private abbrev Entry := Nat × Nat
private def before (x y : Entry) : Bool := x.1 ≤ y.1

private def insert (x : Entry) : Entries → Entries
  | [] => [x]
  | y::ys => if before x y then x::y::ys else y::insert x ys

private def sort : Entries → Entries
  | [] => []
  | x::xs => insert x (sort xs)

private theorem place (x : Entry) (l r : Entries)
    (lt : ∀ y ∈ l, !before x y) (ge : ∀ y ∈ r, before x y) :
    insert x (l ++ r) = l ++ x :: r := by
  induction l with
  | nil =>
    cases r with
    | nil => rfl
    | cons y ys => simp [insert,ge y (by simp)]
  | cons y ys ih =>
    have left : before x y = false := by simpa using lt y (by simp)
    simp [insert,left,ih (fun z h => lt z (by simp [h]))]

private theorem sorted (xs : Entries) : sort xs = xs.mergeSort before := by
  have le : ∀ x y z, before x y → before y z → before x z := by
    simp only [before,decide_eq_true_eq]
    exact fun _ _ _ => Nat.le_trans
  have total : ∀ x y, before x y || before y x := by
    simp only [before,Bool.or_eq_true,decide_eq_true_eq]
    exact fun x y => Nat.le_total _ _
  induction xs with
  | nil => simp [sort]
  | cons x xs ih =>
    obtain ⟨l,r,hx,ht,lt⟩ := List.mergeSort_cons le total x xs
    have order := List.pairwise_mergeSort le total (x::xs)
    rw [hx] at order
    have ge := (List.pairwise_cons.mp (List.pairwise_append.mp order).2.1).1
    rw [sort,ih,hx,ht]
    exact place x l r lt ge

def kernelColumns (s : BinderRead.State) : List Nat :=
  (sort (SparseGoal.slots s)).map (fun e => if storedOrder then e.2 else e.1)

theorem columns (s : BinderRead.State) : kernelColumns s = SparseGoal.projectedColumns s := by
  unfold kernelColumns
  rw [sorted]
  rfl

def translate (n cap : Nat) (bound : MixedInteger.Decls) (goal : MixedGoal.Formula) (ps : List MixedGoal.Formula)
    (hints : Scheduler.Hints) (fuel : Nat) : Option (Nat × Branches) := do
  let (mid,i) ← MixedScalar.run bound cap goal (initial n cap)
  let (out,rs) ← MixedGoal.premises bound cap ps mid
  let cols := kernelColumns out
  let .complete rows := Scheduler.lower (StructuralProjection.graphMap Prefix.rowOf out.arena.nodes) (.accepted i)
      (hypotheses (fun _ => True) rs) (out.lengths.map (fun j => (j,0))) .disabled hints
      (min n cap) fuel cols | none
  return (cols.length,rows)

theorem same (n cap : Nat) (bound : MixedInteger.Decls) (goal : MixedGoal.Formula) (ps : List MixedGoal.Formula)
    (hints : Scheduler.Hints) (fuel : Nat) :
    MixedGoal.translate n cap bound goal ps .disabled hints fuel =
      translate n cap bound goal ps hints fuel := by
  simp only [translate,MixedGoal.translate,columns]
  rfl

def prepare (ds : List MixedDeclarations.Decl) (claim : RawGround.Raw) (ps : List RawGround.Raw)
    (depth : Nat) (hints : Scheduler.Hints) (fuel : Nat) : Option (Nat × Branches) := do
  let bound ← MixedDeclarations.initialize ds ps.length
  let p ← MixedParser.formula depth bound claim
  let ts ← MixedGoal.parsePremises depth bound ps
  translate ds.length MixedDeclarations.maxVars bound p.val ts hints fuel

theorem prepared (ds : List MixedDeclarations.Decl) (claim : RawGround.Raw) (ps : List RawGround.Raw)
    (depth : Nat) (hints : Scheduler.Hints) (fuel : Nat)
    (ok : MixedVisitLimits.eligible claim ps = true) :
    MixedGoal.prepareSource ds claim ps depth .disabled hints fuel =
      prepare ds claim ps depth hints fuel := by
  simp only [MixedGoal.prepareSource,ok,↓reduceIte,MixedGoal.fromRaw,same,prepare]

open EvidenceReplay EvidenceSource

/-- Canonical V4 direct shape only. The field checks and wire round trip
remain part of the equality. Only the matrix calculation is factored out. -/
def direct (e : Expected) (ws : List Weights) : Cert :=
  ⟨e,.direct,[],[],[],ws,false⟩

private def finish (k : Kernel) (f : Nat) (bytes : Bytes) (e : Expected) (ws : List Weights)
    (ms : Option (List Matrix)) : Option Unit := do
  guard (bytes.length ≤ byteLimit)
  guard (identityFields.all (matchesField e e))
  let canonical ← EvidenceWire.canonical (direct e ws)
  guard (canonical == bytes)
  let bs ← ms
  guard (!bs.isEmpty && bs.length == ws.length)
  guard ((bs.zip ws).all (fun (b,w) => MixedReceipt.invoke k f b w))

def pack (p : Option (Nat × Branches)) := p.bind (fun pair => MixedReceipt.pack pair.1 pair.2)

private theorem factored (k : Kernel) (f : Nat) (bytes : Bytes) (e : Expected) (ws : List Weights)
    (p : Option (Nat × Branches)) (r : original bytes = some (direct e ws)) :
    MixedReceipt.replayPrepared p k f original e bytes = finish k f bytes e ws (pack p) := by
  unfold MixedReceipt.replayPrepared accept
  rw [r]
  cases p with
  | none => rfl
  | some pair => cases pair; rfl

theorem replay_rows {k : Kernel} {f : Nat} {bytes : Bytes} {e : Expected} {ws : List Weights}
    {p q : Option (Nat × Branches)} (r : original bytes = some (direct e ws))
    (rows : pack p = pack q) :
    MixedReceipt.replayPrepared p k f original e bytes =
      MixedReceipt.replayPrepared q k f original e bytes := by
  rw [factored _ _ _ _ _ p r,factored _ _ _ _ _ q r,rows]

end Makoto.S1.CoreVC.Native
