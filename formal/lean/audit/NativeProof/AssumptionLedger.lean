import audit.NativeProof.AssumptionLedgerSource

/-! Syntactic absence of assumptions for every item of an accepted Core program.
The predicates do not follow control flow, call graphs, or entry points. -/
namespace NativeProof.AssumptionLedger

inductive Ghost where
  | assertion | assign | call | assume (site : Nat)
  | assertBy (steps : List Ghost) | assertForall (steps : List Ghost)
  | branch (yes no : List Ghost) | cases (arms : List (List Ghost))

inductive Exec where
  | letv | bounds | assign | call | ret | unreachable
  | breakLoop | continueLoop | variantCheck | rangeCheck | drop | spawn | withLock
  | branch (yes no : List Exec) | cases (arms : List (List Exec))
  | loop (head body : List Exec) | ghost (step : Ghost)

inductive Entry where | assume (site : Nat) | axiomDecl (name : Nat)

private def takeEdge (b : Bool) (xs : List α) := if b then xs else []

mutual
  def scanGhost : Ghost → List Entry
    | .assume s => takeEdge Source.assumeEntry [.assume s]
    | .assertBy xs => takeEdge Source.bySteps (scanGhosts xs)
    | .assertForall xs => takeEdge Source.forallSteps (scanGhosts xs)
    | .branch l r => scanGhosts l ++ takeEdge Source.ghostElse (scanGhosts r)
    | .cases xs => scanGhostArms xs
    | _ => []
  termination_by structural x => x
  def scanGhosts : List Ghost → List Entry
    | [] => []
    | g::gs => scanGhost g ++ scanGhosts gs
  termination_by structural xs => xs
  def scanGhostArms : List (List Ghost) → List Entry
    | [] => []
    | b::bs => scanGhosts b ++ takeEdge Source.ghostArmTail (scanGhostArms bs)
  termination_by structural xs => xs
end

mutual
  def freeGhost : Ghost → Prop
    | .assume _ => False
    | .assertBy xs | .assertForall xs => freeGhosts xs
    | .branch l r => freeGhosts l ∧ freeGhosts r
    | .cases xs => freeGhostArms xs
    | _ => True
  termination_by structural x => x
  def freeGhosts : List Ghost → Prop
    | [] => True | g::gs => freeGhost g ∧ freeGhosts gs
  termination_by structural xs => xs
  def freeGhostArms : List (List Ghost) → Prop
    | [] => True | b::bs => freeGhosts b ∧ freeGhostArms bs
  termination_by structural xs => xs
end

mutual
  theorem ghost_exact (g : Ghost) : scanGhost g = [] ↔ freeGhost g := by
    cases g <;> simp [scanGhost,freeGhost,takeEdge,Source.assumeEntry,Source.bySteps,
      Source.forallSteps,Source.ghostElse,ghosts_exact,ghost_arms_exact]
  termination_by structural g
  theorem ghosts_exact (gs : List Ghost) : scanGhosts gs = [] ↔ freeGhosts gs := by
    cases gs <;> simp [scanGhosts,freeGhosts,ghost_exact,ghosts_exact]
  termination_by structural gs
  theorem ghost_arms_exact (arms : List (List Ghost)) : scanGhostArms arms = [] ↔ freeGhostArms arms := by
    cases arms <;> simp [scanGhostArms,freeGhostArms,ghosts_exact,ghost_arms_exact,
      takeEdge,Source.ghostArmTail]
  termination_by structural arms
end

mutual
  def scanExec : Exec → List Entry
    | .branch l r => scanExecs l ++ takeEdge Source.execElse (scanExecs r)
    | .cases xs => scanExecArms xs
    | .loop h b => takeEdge Source.loopHead (scanExecs h) ++ takeEdge Source.loopBody (scanExecs b)
    | .ghost g => takeEdge Source.ghostInExec (scanGhost g)
    | _ => []
  termination_by structural x => x
  def scanExecs : List Exec → List Entry
    | [] => [] | e::es => scanExec e ++ scanExecs es
  termination_by structural xs => xs
  def scanExecArms : List (List Exec) → List Entry
    | [] => [] | b::bs => scanExecs b ++ takeEdge Source.switchTail (scanExecArms bs)
  termination_by structural xs => xs
end

mutual
  def freeExec : Exec → Prop
    | .branch l r | .loop l r => freeExecs l ∧ freeExecs r
    | .cases xs => freeExecArms xs
    | .ghost g => freeGhost g
    | _ => True
  termination_by structural x => x
  def freeExecs : List Exec → Prop
    | [] => True | e::es => freeExec e ∧ freeExecs es
  termination_by structural xs => xs
  def freeExecArms : List (List Exec) → Prop
    | [] => True | b::bs => freeExecs b ∧ freeExecArms bs
  termination_by structural xs => xs
end

mutual
  theorem exec_exact (e : Exec) : scanExec e = [] ↔ freeExec e := by
    cases e <;> simp [scanExec,freeExec,takeEdge,Source.execElse,Source.loopHead,
      Source.loopBody,Source.ghostInExec,execs_exact,exec_arms_exact,ghost_exact]
  termination_by structural e
  theorem execs_exact (es : List Exec) : scanExecs es = [] ↔ freeExecs es := by
    cases es <;> simp [scanExecs,freeExecs,exec_exact,execs_exact]
  termination_by structural es
  theorem exec_arms_exact (arms : List (List Exec)) : scanExecArms arms = [] ↔ freeExecArms arms := by
    cases arms <;> simp [scanExecArms,freeExecArms,execs_exact,exec_arms_exact,takeEdge,Source.switchTail]
  termination_by structural arms
end

structure LemmaItem where
  name : Nat
  body : Option (List Ghost)

structure FunctionItem where
  intrinsic : Bool
  body : Option (List Exec)
  /-- Successful equality of all other required canonical record fields. -/
  otherFieldsMatch : Bool

def lemmaEntries (l : LemmaItem) : List Entry :=
  match l.body with
  | none => takeEdge Source.axiomEntry [.axiomDecl l.name]
  | some steps => scanGhosts steps

def functionEntries (f : FunctionItem) : List Entry :=
  if f.intrinsic then [] else scanExecs (f.body.getD [])

def allEntries (ls : List LemmaItem) (fs : List FunctionItem) : List Entry :=
  (takeEdge Source.allLemmas ls).flatMap lemmaEntries ++
  (takeEdge Source.allFunctions fs).flatMap functionEntries

/-- The validator checks required records at fixed positions. It checks optional
legacy, byte-output and big-integer output records by equality, and host and family
records with a shared shape check. Each check rejects an intrinsic body. -/
def recordOK (f : FunctionItem) := f.otherFieldsMatch && f.body.isNone

def suffixChecks := Source.optionalRecords && Source.byteRecords && Source.schemaRecords

def validated (required optional : List FunctionItem) : Prop :=
  (∀ f ∈ required, Source.fixedRecords = true → recordOK f = true) ∧
  (∀ f ∈ optional, f.intrinsic = true → suffixChecks = true → recordOK f = true)

def checkRecords (required optional : List FunctionItem) : Bool :=
  (required.all fun f => !Source.fixedRecords || recordOK f) &&
  (optional.all fun f => !(f.intrinsic && suffixChecks) || recordOK f)

theorem records_checked {required optional : List FunctionItem}
    (ok : checkRecords required optional = true) : validated required optional := by
  obtain ⟨prefixOK,suffixOK⟩ := Bool.and_eq_true_iff.mp ok
  constructor
  · intro f mem check
    have found := List.all_eq_true.mp prefixOK f mem
    simpa [check] using found
  · intro f mem intrinsic check
    have found := List.all_eq_true.mp suffixOK f mem
    simpa [intrinsic,check] using found

def checkLedger (entries : List Entry) := entries.isEmpty || !Source.rejectNonempty

def noAxiomOrAssume (ls : List LemmaItem) (fs : List FunctionItem) : Prop :=
  (∀ l ∈ ls, ∃ steps, l.body = some steps ∧ freeGhosts steps) ∧
    ∀ f ∈ fs, freeExecs (f.body.getD [])

private theorem scan_empty {f : α → List β} {xs : List α} :
    xs.flatMap f = [] ↔ ∀ x ∈ xs, f x = [] := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons,ih]

theorem admitted (ls : List LemmaItem) (required optional : List FunctionItem)
    (valid : validated required optional)
    (success : checkLedger (allEntries ls (required ++ optional)) = true) :
    noAxiomOrAssume ls (required ++ optional) := by
  have empty : allEntries ls (required ++ optional) = [] := by
    simpa [checkLedger,Source.rejectNonempty] using success
  obtain ⟨hl,hf⟩ := List.append_eq_nil_iff.mp empty
  simp only [takeEdge,Source.allLemmas,Source.allFunctions,if_true,scan_empty] at hl hf
  constructor
  · intro l mem
    have ok := hl l mem
    cases h : l.body with
    | none => simp [lemmaEntries,h,takeEdge,Source.axiomEntry] at ok
    | some steps => exact ⟨steps,rfl,(ghosts_exact _).mp (by simpa [lemmaEntries,h] using ok)⟩
  · intro f mem
    by_cases intrinsic : f.intrinsic = true
    · have canonical : recordOK f = true := by
        rcases List.mem_append.mp mem with left | right
        · exact valid.1 f left (by decide +kernel)
        · exact valid.2 f right intrinsic (by decide +kernel)
      cases eq : f.body with
      | none => simp [freeExecs]
      | some b => simp [recordOK,eq] at canonical
    · exact (execs_exact _).mp (by simpa [functionEntries,intrinsic] using hf f mem)

/-- Other stages can refuse a package. Their success supplies no information
about assumptions and is unnecessary for the implication. -/
def gate (ls : List LemmaItem) (required optional : List FunctionItem) :=
  checkRecords required optional && checkLedger (allEntries ls (required ++ optional))

theorem compiler_admission {ls : List LemmaItem} {required optional : List FunctionItem}
    (ok : gate ls required optional = true) : noAxiomOrAssume ls (required ++ optional) := by
  exact admitted _ _ _ (records_checked (Bool.and_eq_true_iff.mp ok).1)
    (Bool.and_eq_true_iff.mp ok).2

end NativeProof.AssumptionLedger
