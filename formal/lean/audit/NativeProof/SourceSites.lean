import audit.NativeProof.SourceAssumptions
import audit.NativeProof.AxiomCheck

/-! Exact ledger contents for the modeled 0.1 source items.

The inventory walks the source pieces directly. Each occurrence contributes
one entry, even in an unused declaration, an unselected arm or a proof hint.
The lemma table (including axioms) precedes the function table. Within each
table, declaration order and the order of nested occurrences are preserved.

The theorem allows arbitrary numbering of assumption sites. It does not
identify an origin with a particular source span or prove how the parser
and front end produce the modeled pieces. -/
namespace NativeProof.SourceSites
open AssumptionLedger SourceAssumptions

mutual
  def stepEntries : Step → List Entry
    | .assertion | .binding | .call => []
    | .assume n => [.assume n]
    | .byBlock _ body => proofEntries body
    | .branch yes no => proofEntries yes ++ proofEntries no
    | .cases arms => proofArmEntries arms
  termination_by structural t => t
  def proofEntries : List Step → List Entry
    | [] => []
    | x :: xs => stepEntries x ++ proofEntries xs
  termination_by structural xs => xs
  def proofArmEntries : List (List Step) → List Entry
    | [] => []
    | x :: xs => proofEntries x ++ proofArmEntries xs
  termination_by structural xs => xs
end

mutual
  def stmtEntries : Stmt → List Entry
    | .leaf | .assertion none => []
    | .assume n => [.assume n]
    | .assertion (some (_, steps)) | .proof steps => proofEntries steps
    | .block xs | .shortCircuit _ xs => bodyEntries xs
    | .branch a b | .loop a b => bodyEntries a ++ bodyEntries b
    | .cases arms => bodyArmEntries arms
  termination_by structural t => t
  def bodyEntries : List Stmt → List Entry
    | [] => []
    | x :: xs => stmtEntries x ++ bodyEntries xs
  termination_by structural xs => xs
  def bodyArmEntries : List (List Stmt) → List Entry
    | [] => []
    | x :: xs => bodyEntries x ++ bodyArmEntries xs
  termination_by structural xs => xs
end

def lemmaPass : Item → List Entry
  | .lemma _ steps => proofEntries steps
  | .axiomDecl n => [.axiomDecl n]
  | .function _ | .other => []

def fnPass : Item → List Entry
  | .function body => bodyEntries body
  | .lemma _ _ | .axiomDecl _ | .other => []

def entries (items : List Item) : List Entry :=
  items.flatMap lemmaPass ++ items.flatMap fnPass

def number (site : Nat → Nat) : Entry → Entry
  | .assume n => .assume (site n)
  | .axiomDecl n => .axiomDecl n

private theorem append_eq {a b c d : List Entry} (l : a = b) (r : c = d) :
    a ++ c = b ++ d := by rw [l, r]

mutual
  private theorem step_lower (site : Nat → Nat) (s : Step) :
      scanGhost (lower site s) = (stepEntries s).map (number site) := by
    cases s with
    | assertion | binding | call | assume _ => rfl
    | byBlock q xs => cases q <;> exact proof_lower site xs
    | branch a b =>
      rw [stepEntries, List.map_append]
      exact append_eq (proof_lower site a) (proof_lower site b)
    | cases arms => exact proof_arms_lower site arms
  termination_by structural s
  private theorem proof_lower (site : Nat → Nat) (xs : List Step) :
      scanGhosts (lowerList site xs) = (proofEntries xs).map (number site) := by
    cases xs with
    | nil => rfl
    | cons x xs =>
      rw [proofEntries, List.map_append]
      exact append_eq (step_lower site x) (proof_lower site xs)
  termination_by structural xs
  private theorem proof_arms_lower (site : Nat → Nat) (arms : List (List Step)) :
      scanGhostArms (lowerArms site arms) = (proofArmEntries arms).map (number site) := by
    cases arms with
    | nil => rfl
    | cons x xs =>
      rw [proofArmEntries, List.map_append]
      exact append_eq (proof_lower site x) (proof_arms_lower site xs)
  termination_by structural arms
end

private theorem scan_append (xs ys : List Exec) :
    scanExecs (xs ++ ys) = scanExecs xs ++ scanExecs ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [scanExecs, ih, List.append_assoc]

private theorem scan_ghosts (xs : List Ghost) :
    scanExecs (xs.map Exec.ghost) = scanGhosts xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (scanGhost x ++ ·) ih

private theorem scan_one (x : Exec) : scanExecs [x] = scanExec x := List.append_nil _

mutual
  private theorem stmt_lower (site : Nat → Nat) (s : Stmt) :
      scanExecs (lowerStmt site s) = (stmtEntries s).map (number site) := by
    cases s with
    | leaf | assume _ => rfl
    | assertion h =>
      cases h with
      | none => rfl
      | some pair =>
        obtain ⟨q, xs⟩ := pair
        change scanExecs [.ghost (lower site (.byBlock q xs))] = _
        rw [scan_one]
        exact step_lower site (.byBlock q xs)
    | proof xs => exact (scan_ghosts (lowerList site xs)).trans (proof_lower site xs)
    | block xs => exact body_lower site xs
    | branch a b =>
      change scanExecs [.branch (seq site true a) (seq site true b)] = _
      rw [scan_one, stmtEntries, List.map_append]
      exact append_eq (body_lower site a) (body_lower site b)
    | loop a b =>
      change scanExecs [.loop (seq site true a) (seq site true b)] = _
      rw [scan_one, stmtEntries, List.map_append]
      exact append_eq (body_lower site a) (body_lower site b)
    | cases arms =>
      change scanExecs [.cases (lowerStmtArms site arms)] = _
      rw [scan_one]
      exact body_arms_lower site arms
    | shortCircuit and xs =>
      cases and with
      | false =>
        change scanExecs [.branch [.letv] (seq site true xs)] = _
        rw [scan_one]
        exact body_lower site xs
      | true =>
        change scanExecs [.branch (seq site true xs) [.letv]] = _
        rw [scan_one]
        exact (List.append_nil _).trans (body_lower site xs)
  termination_by structural s
  private theorem body_lower (site : Nat → Nat) (xs : List Stmt) :
      scanExecs (seq site true xs) = (bodyEntries xs).map (number site) := by
    cases xs with
    | nil => rfl
    | cons x xs =>
      change scanExecs (lowerStmt site x ++ seq site true xs) = _
      rw [scan_append, bodyEntries, List.map_append, stmt_lower, body_lower]
  termination_by structural xs
  private theorem body_arms_lower (site : Nat → Nat) (arms : List (List Stmt)) :
      scanExecArms (lowerStmtArms site arms) = (bodyArmEntries arms).map (number site) := by
    cases arms with
    | nil => rfl
    | cons x xs =>
      rw [bodyArmEntries, List.map_append]
      exact append_eq (body_lower site x) (body_arms_lower site xs)
  termination_by structural arms
end

private theorem lemmas_lower (site : Nat → Nat) (items : List Item) :
    (coreLemmas site items).flatMap lemmaEntries = (items.flatMap lemmaPass).map (number site) := by
  induction items with
  | nil => rfl
  | cons i items ih =>
    rw [List.flatMap_cons, List.map_append]
    cases i with
    | lemma _ xs => exact append_eq (proof_lower site xs) ih
    | axiomDecl n => exact congrArg ([Entry.axiomDecl n] ++ ·) ih
    | function _ | other => exact ih

private theorem fns_lower (site : Nat → Nat) (items : List Item) :
    (coreFns site items).flatMap functionEntries = (items.flatMap fnPass).map (number site) := by
  induction items with
  | nil => rfl
  | cons i items ih =>
    rw [List.flatMap_cons, List.map_append]
    cases i with
    | function b => exact append_eq (body_lower site b) ih
    | lemma _ _ | axiomDecl _ | other => exact ih

/-- The site function can identify distinct origins. List equality preserves
every occurrence and its position even under such a numbering. -/
theorem exact_numbered (site : Nat → Nat) (items : List Item) :
    allEntries (coreLemmas site items) (coreFns site items) = (entries items).map (number site) := by
  rw [entries, List.map_append]
  exact append_eq (lemmas_lower site items) (fns_lower site items)

theorem exact_entries (items : List Item) :
    allEntries (coreLemmas id items) (coreFns id items) = entries items := by
  have same : number id = id := by funext e; cases e <;> rfl
  rw [exact_numbered, same, List.map_id]

end NativeProof.SourceSites

run_cmd
  checkNativeProofAxioms `NativeProof.SourceSites.exact_numbered
  checkNativeProofAxioms `NativeProof.SourceSites.exact_entries
