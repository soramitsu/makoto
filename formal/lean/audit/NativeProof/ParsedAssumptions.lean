import audit.NativeProof.SourceSites

/-! A projection of parsed 0.1 executable syntax. Retain all operands in
source order, even when a previous operand diverges. Proof steps already
have the shape of SourceAssumptions.Step. A separate observer checks
the projection against lexer spans, validated Core and Ukehi's ledger.
The observer and the selection of children from Rust syntax are trusted. -/
namespace NativeProof.ParsedAssumptions
open AssumptionLedger SourceAssumptions SourceSites

inductive Node where
  | assume (origin : Nat)
  | assertion (hint : Option (Bool × List Step))
  | proof (steps : List Step)
  | operands (args : List Node)
  | block (body : List Node)
  | branch (cond : Node) (yes no : List Node)
  | cases (scrutinee : Node) (arms : List (List Node))
  | loop (cond : Node) (body : List Node)
  | shortCircuit (and : Bool) (lhs rhs : Node)

/- A direct inventory of origins in the projected syntax, before
converting operands, guards and proof blocks to executable pieces. -/
mutual
  def origins : Node → List Entry
    | .assume n => [.assume n]
    | .assertion none => []
    | .assertion (some (_, xs)) | .proof xs => proofEntries xs
    | .operands xs | .block xs => forest xs
    | .branch c a b => origins c ++ forest a ++ forest b
    | .cases c arms => origins c ++ alternatives arms
    | .loop c b => origins c ++ forest b
    | .shortCircuit _ l r => origins l ++ origins r
  termination_by structural n => n
  def forest : List Node → List Entry
    | [] => []
    | n :: ns => origins n ++ forest ns
  termination_by structural ns => ns
  def alternatives : List (List Node) → List Entry
    | [] => []
    | a :: as => forest a ++ alternatives as
  termination_by structural as => as
end

mutual
  def pieces : Node → List Stmt
    | .assume n => [.assume n]
    | .assertion h => [.assertion h]
    | .proof xs => [.proof xs]
    | .operands [] => [.leaf]
    | .operands xs => manyPieces xs
    | .block xs => [.block (manyPieces xs)]
    | .branch c a b => pieces c ++ [.branch (manyPieces a) (manyPieces b)]
    | .cases c arms => pieces c ++ [.cases (armPieces arms)]
    | .loop c b => [.loop (pieces c) (manyPieces b)]
    | .shortCircuit op l r => pieces l ++ [.shortCircuit op (pieces r)]
  termination_by structural n => n
  def manyPieces : List Node → List Stmt
    | [] => []
    | n :: ns => pieces n ++ manyPieces ns
  termination_by structural ns => ns
  def armPieces : List (List Node) → List (List Stmt)
    | [] => []
    | a :: as => manyPieces a :: armPieces as
  termination_by structural as => as
end

private theorem append_body (a b : List Stmt) :
    bodyEntries (a ++ b) = bodyEntries a ++ bodyEntries b := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp [bodyEntries, ih, List.append_assoc]

mutual
  theorem node_exact (n : Node) : bodyEntries (pieces n) = origins n := by
    cases n with
    | assertion h => cases h <;> simp [pieces, bodyEntries, stmtEntries, origins]
    | operands args =>
      cases args with
      | nil => rfl
      | cons a b => exact forest_exact (a :: b)
    | assume _ | proof _ | block _ | branch _ _ _ | loop _ _ | cases _ _ | shortCircuit _ _ _ =>
      simp [pieces, bodyEntries, stmtEntries, origins, append_body, List.append_assoc,
        node_exact, forest_exact, alternatives_exact]
  termination_by structural n
  theorem forest_exact (xs : List Node) : bodyEntries (manyPieces xs) = forest xs := by
    cases xs with
    | nil => rfl
    | cons x xs => rw [manyPieces, append_body, node_exact, forest_exact, forest]
  termination_by structural xs
  theorem alternatives_exact (arms : List (List Node)) :
      bodyArmEntries (armPieces arms) = alternatives arms := by
    cases arms with
    | nil => rfl
    | cons a rest => rw [armPieces, bodyArmEntries, forest_exact, alternatives_exact, alternatives]
  termination_by structural arms
end

inductive Decl where
  | lemma (name : Nat) (steps : List Step)
  | axiomDecl (name : Nat)
  | function (body : List Node)
  | other

def project : Decl → Item
  | .lemma n xs => .lemma n xs
  | .axiomDecl n => .axiomDecl n
  | .function xs => .function (manyPieces xs)
  | .other => .other

def lemmaSites : Decl → List Entry
  | .lemma _ xs => proofEntries xs
  | .axiomDecl n => [.axiomDecl n]
  | .function _ | .other => []

def fnSites : Decl → List Entry
  | .function xs => forest xs
  | .lemma _ _ | .axiomDecl _ | .other => []

def inventory (ds : List Decl) := ds.flatMap lemmaSites ++ ds.flatMap fnSites

theorem projection_exact (ds : List Decl) : entries (ds.map project) = inventory ds := by
  have lem : (fun d => lemmaPass (project d)) = lemmaSites := by funext d; cases d <;> rfl
  have fn : (fun d => fnPass (project d)) = fnSites := by
    funext d
    cases d with
    | function xs => exact forest_exact xs
    | _ => rfl
  simp only [entries, inventory, List.flatMap_map, lem, fn]

theorem ledger_exact (ds : List Decl) (site : Nat → Nat) :
    allEntries (coreLemmas site (ds.map project)) (coreFns site (ds.map project)) =
      (inventory ds).map (number site) := by
  rw [exact_numbered, projection_exact]

/-- Canonical required records have no bodies. Their presence does not
change either the inventory or the decision, even with repeated site IDs. -/
theorem gate_exact (ds : List Decl) (site : Nat → Nat) (required : List FunctionItem)
    (valid : ∀ f ∈ required, recordOK f = true) :
    gate (coreLemmas site (ds.map project)) required (coreFns site (ds.map project)) =
      (inventory ds).isEmpty := by
  have ordinary : ∀ f ∈ coreFns site (ds.map project), f.intrinsic = false := by
    intro f member
    simp only [coreFns, SourceAssumptionRules.keepFn, if_true, List.mem_flatMap,
      List.mem_singleton] at member
    obtain ⟨_, _, rfl⟩ := member
    rfl
  have records : checkRecords required (coreFns site (ds.map project)) = true := by
    simp only [checkRecords, Bool.and_eq_true, List.all_eq_true]
    constructor
    · intro f member
      simp [valid f member]
    · intro f member
      simp [ordinary f member]
  have empty : required.flatMap functionEntries = [] := by
    apply List.flatMap_eq_nil_iff.mpr
    intro f member
    have h := valid f member
    cases eq : f.body with
    | none => simp [functionEntries, eq, scanExecs]
    | some _ => simp [recordOK, eq] at h
  have skip : ∀ ls fs, allEntries ls (required ++ fs) = allEntries ls fs := by
    intro ls fs
    change ls.flatMap lemmaEntries ++ (required ++ fs).flatMap functionEntries =
      ls.flatMap lemmaEntries ++ fs.flatMap functionEntries
    rw [List.flatMap_append, empty, List.nil_append]
  rw [gate, records, skip, ledger_exact]
  cases inventory ds <;> rfl

end NativeProof.ParsedAssumptions

run_cmd
  checkNativeProofAxioms `NativeProof.ParsedAssumptions.node_exact
  checkNativeProofAxioms `NativeProof.ParsedAssumptions.projection_exact
  checkNativeProofAxioms `NativeProof.ParsedAssumptions.ledger_exact
  checkNativeProofAxioms `NativeProof.ParsedAssumptions.gate_exact
