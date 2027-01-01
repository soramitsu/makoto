import audit.NativeProof.AssumptionLedger
import audit.NativeProof.SourceAssumptionRules

/-! Source assumption inventory over a modeled 0.1 item and piece list, down to the
Core ledger gate of `AssumptionLedger`.

`Step` is a modeled proof step and `Stmt` a modeled executable piece; both nest
arbitrarily. An executable expression is represented by hand-chosen pieces in
evaluation order: a block expression, an `if` (an `else if` is a branch that is
the only piece of the else block), a `match` (each arm body is the list of its
own pieces), and the right operand of `&&` or `||` (`shortCircuit`), which the
front end lowers into one arm of a Core branch whose other arm only assigns the
short-circuit constant. A `while` loop carries the pieces of its condition and
its body. The leaf piece stands for every statement and operand that contains
neither a block nor proof code.

The companion `ParsedAssumptions` module maps a projection of parsed syntax
to these pieces. An observer supplies that projection. Neither model
proves which children the compiler accepts when an earlier child never
completes. In the compiler,
an index following a diverging base is unreachable. A repeat length is
checked as a constant regardless of the element's reachability.
`source_assumption_cases.sh` checks both decisions on the actual compiler.
The theorems below concern the modeled list.

Each Boolean of `SourceAssumptionRules` is set by `lowering.sh source_assumptions` from
the presence of one reviewed text snippet in `toolchain/front`; the parser and
the 0.1 profile check in `toolchain/syntax` contribute only to its digest. A
recognized textual weakening sets a Boolean to `false`, and this module then
fails to compile; that tests the sensitivity of the proof to the flag, not the
behavior of the changed front end, which is never compiled.

Three functions of the front end serve two Booleans each. `statements` runs the
statements of a nested block and of a function body, so `blockStatements` and
`bodyStatements` are read at its two calls. `assume_kind` serves a proof step
and an executable statement, so `assumeIsRecorded` and `execAssume` are read at
its two calls. One test of `collect_item` enters lemmas and axioms in the lemma
table, so `registerLemma` and `registerAxiom` are its two halves. A change of
the shared text itself changes the digest and is refused. -/
namespace NativeProof.SourceAssumptions
open AssumptionLedger SourceAssumptionRules

/-- Modeled proof steps, chosen by hand (there is no map from parsed syntax).
The Bool of `byBlock` selects `assert forall … by { }`. -/
inductive Step where
  | assertion | binding | call | assume (origin : Nat)
  | byBlock (universal : Bool) (steps : List Step)
  | branch (yes no : List Step) | cases (arms : List (List Step))

/-- Modeled executable pieces, chosen by hand (see the module comment). The
hint of an assertion is absent for `auto`, `arith`, `bits`, `compute` and
`unfold`; otherwise it carries the universal flag and the steps of the proof
block. -/
inductive Stmt where
  | leaf
  | assume (origin : Nat)
  | assertion (hint : Option (Bool × List Step))
  | proof (steps : List Step)
  | block (stmts : List Stmt)
  | branch (yes no : List Stmt)
  | cases (arms : List (List Stmt))
  | loop (cond body : List Stmt)
  | shortCircuit (and : Bool) (rhs : List Stmt)

mutual
  def clean : Step → Prop
    | .assume _ => False
    | .byBlock _ body => cleanList body
    | .branch a b => cleanList a ∧ cleanList b
    | .cases arms => cleanArms arms
    | _ => True
  termination_by structural t => t
  def cleanList : List Step → Prop
    | [] => True | a :: t => clean a ∧ cleanList t
  termination_by structural t => t
  def cleanArms : List (List Step) → Prop
    | [] => True | a :: t => cleanList a ∧ cleanArms t
  termination_by structural t => t
end

mutual
  def lower (site : Nat → Nat) : Step → Ghost
    | .assertion => .assertion | .binding => .assign | .call => .call
    | .assume n => if assumeIsRecorded then .assume (site n) else .assertion
    | .byBlock true xs => .assertForall (if forallBody then lowerList site xs else [])
    | .byBlock false xs => .assertBy (if assertBody then lowerList site xs else [])
    | .branch a b => .branch (if trueBranch then lowerList site a else []) (if falseBranch then lowerList site b else [])
    | .cases arms => .cases (lowerArms site arms)
  termination_by structural t => t
  def lowerList (site : Nat → Nat) : List Step → List Ghost
    | [] => [] | x :: xs => lower site x :: (if allSteps then lowerList site xs else [])
  termination_by structural t => t
  def lowerArms (site : Nat → Nat) : List (List Step) → List (List Ghost)
    | [] => [] | x :: xs => lowerList site x :: (if allArms then lowerArms site xs else [])
  termination_by structural t => t
end

mutual
  theorem step_exact (site : Nat → Nat) (t : Step) : freeGhost (lower site t) ↔ clean t := by
    cases t with
    | byBlock q xs => cases q <;> simp [lower,clean,freeGhost,assertBody,forallBody,list_exact]
    | branch a b => simp [lower,clean,freeGhost,trueBranch,falseBranch,list_exact]
    | cases arms => simp [lower,clean,freeGhost,arms_exact]
    | assume _ => simp [lower,assumeIsRecorded,clean,freeGhost]
    | assertion | binding | call => rfl
  termination_by structural t
  theorem list_exact (site : Nat → Nat) (xs : List Step) : freeGhosts (lowerList site xs) ↔ cleanList xs := by
    cases xs with
    | nil => rfl
    | cons x xs => simp [lowerList,freeGhosts,cleanList,allSteps,step_exact,list_exact]
  termination_by structural xs
  theorem arms_exact (site : Nat → Nat) (xs : List (List Step)) : freeGhostArms (lowerArms site xs) ↔ cleanArms xs := by
    cases xs with
    | nil => rfl
    | cons x xs => simp [lowerArms,freeGhostArms,cleanArms,allArms,list_exact,arms_exact]
  termination_by structural xs
end

/-- Model of `assert_kind`: the same lowering for an executable assertion and
an assertion proof step. -/
def assertStep : Option (Bool × List Step) → Step
  | none => .assertion
  | some (universal, steps) => .byBlock universal steps

mutual
  def cleanStmt : Stmt → Prop
    | .assume _ => False
    | .assertion h => clean (assertStep h)
    | .proof xs => cleanList xs
    | .block xs => cleanStmts xs
    | .branch a b => cleanStmts a ∧ cleanStmts b
    | .cases arms => cleanStmtArms arms
    | .loop c b => cleanStmts c ∧ cleanStmts b
    | .shortCircuit _ rhs => cleanStmts rhs
    | .leaf => True
  termination_by structural t => t
  def cleanStmts : List Stmt → Prop
    | [] => True | a :: t => cleanStmt a ∧ cleanStmts t
  termination_by structural t => t
  def cleanStmtArms : List (List Stmt) → Prop
    | [] => True | a :: t => cleanStmts a ∧ cleanStmtArms t
  termination_by structural t => t
end

/-- Model of `emit`, which appends to the current block, and of `open` and
`close`, which return the statements emitted between them for the branch, switch and loop
constructors to embed. -/
def subBlock (xs : List Exec) : List Exec := if subBlockResult then xs else []
def emitted (xs : List Exec) : List Exec := if emitPush then xs else []

mutual
  /-- Model of `value` and `statement`: the Core statements emitted for one
  modeled piece. The Bool argument of `seq` is a model flag that retains the
  tail of a statement sequence; the loop over statements has no such
  argument. A leaf is emitted as one `.letv`, a stand-in for the assume-free
  Core of a piece without blocks or proof code. -/
  def lowerStmt (site : Nat → Nat) : Stmt → List Exec
    | .leaf => emitted [.letv]
    | .assume n => emitted [.ghost (if execAssume then .assume (site n) else .assertion)]
    | .assertion h => if execAssert then emitted [.ghost (lower site (assertStep h))] else []
    | .proof xs => emitted ((if execProof then lowerList site xs else (lowerList site xs).take 1).map .ghost)
    | .block xs => if blockExpr then seq site blockStatements xs else []
    | .branch a b => emitted [.branch (if ifThen then subBlock (seq site blockStatements a) else [])
        (if ifElse then subBlock (seq site blockStatements b) else [])]
    | .cases arms => emitted [.cases (lowerStmtArms site arms)]
    | .loop c b => emitted [.loop (if whileHead then subBlock (seq site true c) else [])
        (if whileBody then subBlock (seq site blockStatements b) else [])]
    | .shortCircuit and rhs =>
      let operand := if shortCircuitRhs then subBlock (seq site true rhs) else []
      emitted [if and then .branch operand [.letv] else .branch [.letv] operand]
  termination_by structural t => t
  def seq (site : Nat → Nat) (all : Bool) : List Stmt → List Exec
    | [] => [] | x :: xs => lowerStmt site x ++ (if all then seq site all xs else [])
  termination_by structural t => t
  def lowerStmtArms (site : Nat → Nat) : List (List Stmt) → List (List Exec)
    | [] => [] | x :: xs => (if matchArms then subBlock (seq site true x) else []) :: lowerStmtArms site xs
  termination_by structural t => t
end

theorem freeExecs_append (xs ys : List Exec) : freeExecs (xs ++ ys) ↔ freeExecs xs ∧ freeExecs ys := by
  induction xs with
  | nil => simp [freeExecs]
  | cons x xs ih => simp [freeExecs, ih, and_assoc]

theorem freeExecs_ghosts (gs : List Ghost) : freeExecs (gs.map .ghost) ↔ freeGhosts gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp [freeExecs, freeExec, freeGhosts, ih]

mutual
  theorem stmt_exact (site : Nat → Nat) (t : Stmt) : freeExecs (lowerStmt site t) ↔ cleanStmt t := by
    cases t with
    | leaf => simp [lowerStmt, emitted, emitPush, freeExecs, freeExec, cleanStmt]
    | assume _ => simp [lowerStmt, emitted, emitPush, execAssume, freeExecs, freeExec, freeGhost, cleanStmt]
    | assertion h =>
      simp [lowerStmt, emitted, emitPush, execAssert, freeExecs, freeExec, cleanStmt, step_exact]
    | proof xs => simp [lowerStmt, emitted, emitPush, execProof, freeExecs_ghosts, cleanStmt, list_exact]
    | block xs => simp [lowerStmt, blockExpr, blockStatements, cleanStmt, seq_exact]
    | branch a b =>
      simp [lowerStmt, emitted, emitPush, ifThen, ifElse, subBlock, subBlockResult, blockStatements,
        freeExecs, freeExec, cleanStmt, seq_exact]
    | cases arms => simp [lowerStmt, emitted, emitPush, freeExecs, freeExec, cleanStmt, arms_stmt_exact]
    | loop c b =>
      simp [lowerStmt, emitted, emitPush, whileHead, whileBody, subBlock, subBlockResult, blockStatements,
        freeExecs, freeExec, cleanStmt, seq_exact]
    | shortCircuit and rhs =>
      cases and <;> simp [lowerStmt, emitted, emitPush, shortCircuitRhs, subBlock, subBlockResult,
        freeExecs, freeExec, cleanStmt, seq_exact]
  termination_by structural t
  theorem seq_exact (site : Nat → Nat) (xs : List Stmt) : freeExecs (seq site true xs) ↔ cleanStmts xs := by
    cases xs with
    | nil => rfl
    | cons x xs => simp [seq, freeExecs_append, cleanStmts, stmt_exact, seq_exact]
  termination_by structural xs
  theorem arms_stmt_exact (site : Nat → Nat) (xs : List (List Stmt)) :
      freeExecArms (lowerStmtArms site xs) ↔ cleanStmtArms xs := by
    cases xs with
    | nil => rfl
    | cons x xs =>
      simp [lowerStmtArms, matchArms, subBlock, subBlockResult, freeExecArms, cleanStmtArms, seq_exact,
        arms_stmt_exact]
  termination_by structural xs
end

/-- Modeled items, in file order. Specification functions, types, constants
and examples are `other` and count as clean. That they carry no admitted
`assume` is checked on fixtures (the parser refuses `assume` in a
specification block and the constant evaluator refuses statements), not
proved; a contract declaration and its implementation body are not paired. -/
inductive Item where
  | lemma (name : Nat) (steps : List Step)
  | axiomDecl (name : Nat)
  | function (body : List Stmt)
  | other

structure ParsedLemma where
  name : Nat
  body : Option (List Step)

/-- Model of `collect_item` and `collect_fn`: the lemma table, axioms included, and the
function table in item order. -/
def lemmaTable : List Item → List ParsedLemma
  | [] => []
  | .lemma n xs :: t => (if registerLemma then [⟨n, some xs⟩] else []) ++ lemmaTable t
  | .axiomDecl n :: t => (if registerAxiom then [⟨n, none⟩] else []) ++ lemmaTable t
  | _ :: t => lemmaTable t

def fnTable : List Item → List (List Stmt)
  | [] => []
  | .function b :: t => (if registerFn then [b] else []) ++ fnTable t
  | _ :: t => fnTable t

/-- Model of `lemma_item`. The entry buffer starts empty in 0.1 because
the loader excludes trait laws. The proof must be appended before numbering. -/
def lowerLemma (site : Nat → Nat) (l : ParsedLemma) : LemmaItem :=
  ⟨l.name, match l.body with
    | none => if axiomAbsentBody then none else some []
    | some steps => some (if lemmaProof then lowerList site steps else [])⟩

/-- Model of `function`: the body block closed after `fn_body`. -/
def lowerFn (site : Nat → Nat) (body : List Stmt) : FunctionItem :=
  ⟨false, some (if fnBody then seq site bodyStatements body else []), true⟩

/-- Model of `elaborate` for 0.1. The loader excludes generic declarations,
so the template filters cannot skip any entry. -/
def coreLemmas (site : Nat → Nat) (items : List Item) : List LemmaItem :=
  (lemmaTable items).flatMap fun l => if keepLemma then [lowerLemma site l] else []

def coreFns (site : Nat → Nat) (items : List Item) : List FunctionItem :=
  (fnTable items).flatMap fun b => if keepFn then [lowerFn site b] else []

/-- Cleanliness of a modeled item list: no modeled item is an Axiom item and no
represented lemma or function body contains an `assume` piece. -/
def sourceClean (items : List Item) : Prop :=
  ∀ i ∈ items, match i with
    | .lemma _ xs => cleanList xs
    | .axiomDecl _ => False
    | .function b => cleanStmts b
    | .other => True

private theorem mem_lemmaTable_lemma {items : List Item} {n : Nat} {xs : List Step}
    (h : Item.lemma n xs ∈ items) : (⟨n, some xs⟩ : ParsedLemma) ∈ lemmaTable items := by
  induction items with
  | nil => cases h
  | cons i t ih =>
    rcases List.mem_cons.mp h with rfl | tail
    · simp [lemmaTable, registerLemma]
    · have found := ih tail
      cases i <;> simp [lemmaTable, found]

private theorem mem_lemmaTable_axiom {items : List Item} {n : Nat}
    (h : Item.axiomDecl n ∈ items) : (⟨n, none⟩ : ParsedLemma) ∈ lemmaTable items := by
  induction items with
  | nil => cases h
  | cons i t ih =>
    rcases List.mem_cons.mp h with rfl | tail
    · simp [lemmaTable, registerAxiom]
    · have found := ih tail
      cases i <;> simp [lemmaTable, found]

private theorem mem_fnTable {items : List Item} {b : List Stmt}
    (h : Item.function b ∈ items) : b ∈ fnTable items := by
  induction items with
  | nil => cases h
  | cons i t ih =>
    rcases List.mem_cons.mp h with rfl | tail
    · simp [fnTable, registerFn]
    · have found := ih tail
      cases i <;> simp [fnTable, found]

/-- For an arbitrary modeled item list, an arbitrary required record list and
an arbitrary list after the modeled function table, if the modeled Core lemma
and function tables pass the modeled ledger gate, then no modeled item is an
Axiom item and no represented lemma or function body contains an `assume`
piece, at any nesting of the modeled constructors, used or not. The gate checks
the required prefix and the tagged intrinsic records in the remainder, which
may also contain ordinary functions. The site numbering is arbitrary. This says
nothing about sites, multiplicity or spans of ledger entries, nor about source
positions the model does not represent. -/
theorem admitted_source (items : List Item) (site : Nat → Nat) (required suffix : List FunctionItem)
    (ok : gate (coreLemmas site items) required (coreFns site items ++ suffix) = true) :
    sourceClean items := by
  have admitted := compiler_admission ok
  intro i member
  cases i with
  | lemma n xs =>
    have core : lowerLemma site ⟨n, some xs⟩ ∈ coreLemmas site items := by
      simp only [coreLemmas, keepLemma, if_true, List.mem_flatMap, List.mem_singleton]
      exact ⟨_, mem_lemmaTable_lemma member, rfl⟩
    obtain ⟨steps, eq, free⟩ := admitted.1 _ core
    simp only [lowerLemma, lemmaProof, if_true, Option.some.injEq] at eq
    exact (list_exact site xs).mp (eq ▸ free)
  | axiomDecl n =>
    have core : lowerLemma site ⟨n, none⟩ ∈ coreLemmas site items := by
      simp only [coreLemmas, keepLemma, if_true, List.mem_flatMap, List.mem_singleton]
      exact ⟨_, mem_lemmaTable_axiom member, rfl⟩
    obtain ⟨steps, eq, _⟩ := admitted.1 _ core
    simp [lowerLemma, axiomAbsentBody] at eq
  | function b =>
    have core : lowerFn site b ∈ required ++ (coreFns site items ++ suffix) := by
      refine List.mem_append_right _ (List.mem_append_left _ ?_)
      simp only [coreFns, keepFn, if_true, List.mem_flatMap, List.mem_singleton]
      exact ⟨_, mem_fnTable member, rfl⟩
    have free := admitted.2 _ core
    simpa [lowerFn, fnBody, bodyStatements, seq_exact] using free
  | other => trivial

end NativeProof.SourceAssumptions
