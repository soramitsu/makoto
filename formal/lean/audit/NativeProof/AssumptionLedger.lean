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

theorem ghost_arms_flat (arms : List (List Ghost)) :
    scanGhostArms arms = arms.flatMap scanGhosts := by
  induction arms with
  | nil => rfl
  | cons a t ih => simp [scanGhostArms, takeEdge, Source.ghostArmTail, ih]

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

theorem exec_arms_flat (arms : List (List Exec)) :
    scanExecArms arms = arms.flatMap scanExecs := by
  induction arms with
  | nil => rfl
  | cons a t ih => simp [scanExecArms, takeEdge, Source.switchTail, ih]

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

/-! The generator keeps the open lists of a body on a stack of its own and has
no limit on the nesting. A frame is the rest of one open list. Each turn takes
the first member of the innermost frame, records it and opens its lists. -/
inductive Frame where | block (rest : List Exec) | steps (rest : List Ghost)

private def eachArm (b : Bool) (xs : List α) := xs.take 1 ++ takeEdge b (xs.drop 1)

def ghostOwn : Ghost → List Entry
  | .assume s => takeEdge Source.assumeEntry [.assume s]
  | _ => []

def ghostOpens : Ghost → List Frame
  | .assertBy xs => takeEdge Source.bySteps [.steps xs]
  | .assertForall xs => takeEdge Source.forallSteps [.steps xs]
  | .branch l r => .steps l :: takeEdge Source.ghostElse [.steps r]
  | .cases arms => (eachArm Source.ghostArmTail arms).map .steps
  | _ => []

def execOwn : Exec → List Entry
  | .ghost g => takeEdge Source.ghostInExec (ghostOwn g)
  | _ => []

def execOpens : Exec → List Frame
  | .branch l r => .block l :: takeEdge Source.execElse [.block r]
  | .cases arms => (eachArm Source.switchTail arms).map .block
  | .loop h b => takeEdge Source.loopHead [.block h] ++ takeEdge Source.loopBody [.block b]
  | .ghost g => takeEdge Source.ghostInExec (ghostOpens g)
  | _ => []

/-- `Drains stack out`: the walk that starts with this stack ends and has
recorded `out`. -/
inductive Drains : List Frame → List Entry → Prop where
  | done : Drains [] []
  | popBlock : Drains rest out → Drains (.block [] :: rest) out
  | popSteps : Drains rest out → Drains (.steps [] :: rest) out
  | statement : Drains (execOpens e ++ .block es :: rest) out →
      Drains (.block (e :: es) :: rest) (execOwn e ++ out)
  | step : Drains (ghostOpens g ++ .steps gs :: rest) out →
      Drains (.steps (g :: gs) :: rest) (ghostOwn g ++ out)

def scanFrame : Frame → List Entry
  | .block es => scanExecs es
  | .steps gs => scanGhosts gs

theorem ghost_opens (g : Ghost) : ghostOwn g ++ (ghostOpens g).flatMap scanFrame = scanGhost g := by
  cases g with
  | cases arms => cases arms <;> simp [ghostOwn, ghostOpens, eachArm, takeEdge, Source.ghostArmTail,
      scanGhost, scanGhostArms, scanFrame, ghost_arms_flat, List.flatMap_map]
  | _ => simp [ghostOwn, ghostOpens, takeEdge, Source.bySteps, Source.forallSteps, Source.ghostElse,
      scanGhost, scanFrame]

theorem exec_opens (e : Exec) : execOwn e ++ (execOpens e).flatMap scanFrame = scanExec e := by
  cases e with
  | cases arms => cases arms <;> simp [execOwn, execOpens, eachArm, takeEdge, Source.switchTail,
      scanExec, scanExecArms, scanFrame, exec_arms_flat, List.flatMap_map]
  | ghost g => simp [execOwn, execOpens, takeEdge, Source.ghostInExec, scanExec, ghost_opens]
  | _ => simp [execOwn, execOpens, takeEdge, Source.execElse, Source.loopHead, Source.loopBody,
      scanExec, scanFrame]

/-- Whatever a walk records is the scan of the bodies on its stack, in order. -/
theorem drains_exact {stack : List Frame} {out : List Entry} (h : Drains stack out) :
    out = stack.flatMap scanFrame := by
  induction h with
  | done => rfl
  | popBlock _ ih => simpa [scanFrame, scanExecs] using ih
  | popSteps _ ih => simpa [scanFrame, scanGhosts] using ih
  | @statement e es rest out _ ih =>
    rw [ih, List.flatMap_append, ← List.append_assoc, exec_opens]
    simp [scanFrame, scanExecs]
  | @step g gs rest out _ ih =>
    rw [ih, List.flatMap_append, ← List.append_assoc, ghost_opens]
    simp [scanFrame, scanGhosts]

private theorem each_arm (xs : List α) : eachArm true xs = xs :=
  List.take_append_drop 1 xs

mutual
  theorem ghost_drains (g : Ghost) (rest : List Frame) (some : ∃ out, Drains rest out) :
      ∃ out, Drains (ghostOpens g ++ rest) out := by
    cases g with
    | assertBy xs => exact ghosts_drain xs rest some
    | assertForall xs => exact ghosts_drain xs rest some
    | branch l r => exact ghosts_drain l _ (ghosts_drain r rest some)
    | cases arms =>
      have opened := ghost_arms_drain arms rest some
      simpa [ghostOpens, Source.ghostArmTail, each_arm] using opened
    | assertion | assign | call | assume _ => exact some
  termination_by structural g
  theorem ghosts_drain (gs : List Ghost) (rest : List Frame) (some : ∃ out, Drains rest out) :
      ∃ out, Drains (.steps gs :: rest) out := by
    cases gs with
    | nil => exact some.elim fun out h => ⟨out, .popSteps h⟩
    | cons g gs =>
      exact (ghost_drains g _ (ghosts_drain gs rest some)).elim fun _ h => ⟨_, .step h⟩
  termination_by structural gs
  theorem ghost_arms_drain (arms : List (List Ghost)) (rest : List Frame)
      (some : ∃ out, Drains rest out) : ∃ out, Drains (arms.map .steps ++ rest) out := by
    cases arms with
    | nil => exact some
    | cons a arms => exact ghosts_drain a _ (ghost_arms_drain arms rest some)
  termination_by structural arms
end

mutual
  theorem exec_drains (e : Exec) (rest : List Frame) (some : ∃ out, Drains rest out) :
      ∃ out, Drains (execOpens e ++ rest) out := by
    cases e with
    | branch l r => exact execs_drain l _ (execs_drain r rest some)
    | loop h b => exact execs_drain h _ (execs_drain b rest some)
    | cases arms =>
      have opened := exec_arms_drain arms rest some
      simpa [execOpens, Source.switchTail, each_arm] using opened
    | ghost g => exact ghost_drains g rest some
    | letv | bounds | assign | call | ret | unreachable | breakLoop | continueLoop
    | variantCheck | rangeCheck | drop | spawn | withLock => exact some
  termination_by structural e
  theorem execs_drain (es : List Exec) (rest : List Frame) (some : ∃ out, Drains rest out) :
      ∃ out, Drains (.block es :: rest) out := by
    cases es with
    | nil => exact some.elim fun out h => ⟨out, .popBlock h⟩
    | cons e es =>
      exact (exec_drains e _ (execs_drain es rest some)).elim fun _ h => ⟨_, .statement h⟩
  termination_by structural es
  theorem exec_arms_drain (arms : List (List Exec)) (rest : List Frame)
      (some : ∃ out, Drains rest out) : ∃ out, Drains (arms.map .block ++ rest) out := by
    cases arms with
    | nil => exact some
    | cons a arms => exact execs_drain a _ (exec_arms_drain arms rest some)
  termination_by structural arms
end

/-- The walk over a function body ends, and it records exactly the entries of
the scan, at any nesting. -/
theorem walk_body (body : List Exec) (out : List Entry) :
    Drains [.block body] out ↔ out = scanExecs body := by
  constructor
  · intro h
    simpa [scanFrame] using drains_exact h
  · rintro rfl
    obtain ⟨out, h⟩ := execs_drain body [] ⟨[], .done⟩
    simpa [drains_exact h, scanFrame] using h

/-- The same for the steps of a lemma. -/
theorem walk_proof (steps : List Ghost) (out : List Entry) :
    Drains [.steps steps] out ↔ out = scanGhosts steps := by
  constructor
  · intro h
    simpa [scanFrame] using drains_exact h
  · rintro rfl
    obtain ⟨out, h⟩ := ghosts_drain steps [] ⟨[], .done⟩
    simpa [drains_exact h, scanFrame] using h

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
