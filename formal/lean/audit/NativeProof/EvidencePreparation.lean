import audit.NativeProof.EvidenceWire

/-! The certificate profile chooses the interpretation of the goal. The
original replay base, obligation ID and statement digest remain unchanged.
Preparation functions are supplied by the verifier and may decline. -/
namespace NativeProof.EvidencePreparation
open EvidenceSource EvidenceReplay EvidenceWire

inductive Mode where
  | original | prepared | halves | push | host | crypto | ctor | guarded | records | finite
  | equality | sequences | contracts | models | symbolic | closed_store | record_paths | structural_wf | fold_step
  | map_cancel | map_updates | record_concat | joined_reads | branch_reads | vector_slice | field_slice
  | frame_reads | big_integers | signed_ranges | offset_frames
  deriving DecidableEq

/-- Only a rules-2 package can select a preparation. Every specialized
certificate must explicitly request its preparation. -/
def select (expected actual : String) (flag : Bool) : Option Mode :=
  if expected = profile4 then
    if actual = finiteContracts ∧ flag then some .contracts
    else if actual = contractModels ∧ flag then some .models
    else if actual = symbolicModels ∧ flag then some .symbolic
    else if actual = joinedReads ∧ flag then some .joined_reads
    else if actual = branchReads ∧ flag then some .branch_reads
    else if actual = frameReads ∧ flag then some .frame_reads
    else if actual = signedRanges ∧ flag then some .signed_ranges
    else if actual = offsetFrames ∧ flag then some .offset_frames
    else if actual = contiguous ∧ flag then some .halves
    else if actual = guardedPush ∧ flag then some .push
    else if actual = hostEquality ∧ flag then some .host
    else if actual = cryptoEquality ∧ flag then some .crypto
    else if actual = closedConstructor ∧ flag then some .ctor
    else if actual = guardedData ∧ flag then some .guarded
    else if actual = recordCases ∧ flag then some .records
    else if actual = finiteCollections ∧ flag then some .finite
    else if actual = constructorEquality ∧ flag then some .equality
    else if actual = recordSequences ∧ flag then some .sequences
    else if actual = closedStore ∧ flag then some .closed_store
    else if actual = recordPaths ∧ flag then some .record_paths
    else if actual = structuralWf ∧ flag then some .structural_wf
    else if actual = foldStep ∧ flag then some .fold_step
    else if actual = mapCancel ∧ flag then some .map_cancel
    else if actual = mapUpdates ∧ flag then some .map_updates
    else if actual = recordConcat ∧ flag then some .record_concat
    else if actual = vectorSlice ∧ flag then some .vector_slice
    else if actual = fieldSlice ∧ flag then some .field_slice
    else if actual = bigIntegers ∧ flag then some .big_integers
    else if actual = expected then some (if flag then .prepared else .original)
    else none
  else if expected = profile ∧ actual = expected ∧ !flag then some .original
  else none

-- Each recognized identity is checked against every preparation.
set_option maxHeartbeats 400000 in
theorem selected (p q : String) (flag : Bool) :
    (select p q flag = some .contracts ↔ p = profile4 ∧ q = finiteContracts ∧ flag = true) ∧
    (select p q flag = some .models ↔ p = profile4 ∧ q = contractModels ∧ flag = true) ∧
    (select p q flag = some .symbolic ↔ p = profile4 ∧ q = symbolicModels ∧ flag = true) ∧
    (select p q flag = some .joined_reads ↔ p = profile4 ∧ q = joinedReads ∧ flag = true) ∧
    (select p q flag = some .branch_reads ↔ p = profile4 ∧ q = branchReads ∧ flag = true) ∧
    (select p q flag = some .frame_reads ↔ p = profile4 ∧ q = frameReads ∧ flag = true) ∧
    (select p q flag = some .signed_ranges ↔ p = profile4 ∧ q = signedRanges ∧ flag = true) ∧
    (select p q flag = some .offset_frames ↔ p = profile4 ∧ q = offsetFrames ∧ flag = true) ∧
    (select p q flag = some .halves ↔ p = profile4 ∧ q = contiguous ∧ flag = true) ∧
    (select p q flag = some .push ↔ p = profile4 ∧ q = guardedPush ∧ flag = true) ∧
    (select p q flag = some .host ↔ p = profile4 ∧ q = hostEquality ∧ flag = true) ∧
    (select p q flag = some .crypto ↔ p = profile4 ∧ q = cryptoEquality ∧ flag = true) ∧
    (select p q flag = some .ctor ↔ p = profile4 ∧ q = closedConstructor ∧ flag = true) ∧
    (select p q flag = some .guarded ↔ p = profile4 ∧ q = guardedData ∧ flag = true) ∧
    (select p q flag = some .records ↔ p = profile4 ∧ q = recordCases ∧ flag = true) ∧
    (select p q flag = some .finite ↔ p = profile4 ∧ q = finiteCollections ∧ flag = true) ∧
    (select p q flag = some .equality ↔ p = profile4 ∧ q = constructorEquality ∧ flag = true) ∧
    (select p q flag = some .sequences ↔ p = profile4 ∧ q = recordSequences ∧ flag = true) ∧
    (select p q flag = some .closed_store ↔ p = profile4 ∧ q = closedStore ∧ flag = true) ∧
    (select p q flag = some .record_paths ↔ p = profile4 ∧ q = recordPaths ∧ flag = true) ∧
    (select p q flag = some .structural_wf ↔ p = profile4 ∧ q = structuralWf ∧ flag = true) ∧
    (select p q flag = some .fold_step ↔ p = profile4 ∧ q = foldStep ∧ flag = true) ∧
    (select p q flag = some .map_cancel ↔ p = profile4 ∧ q = mapCancel ∧ flag = true) ∧
    (select p q flag = some .map_updates ↔ p = profile4 ∧ q = mapUpdates ∧ flag = true) ∧
    (select p q flag = some .record_concat ↔ p = profile4 ∧ q = recordConcat ∧ flag = true) ∧
    (select p q flag = some .vector_slice ↔ p = profile4 ∧ q = vectorSlice ∧ flag = true) ∧
    (select p q flag = some .field_slice ↔ p = profile4 ∧ q = fieldSlice ∧ flag = true) ∧
    (select p q flag = some .big_integers ↔ p = profile4 ∧ q = bigIntegers ∧ flag = true) ∧
    (select p q flag = some .prepared ↔ p = profile4 ∧ q = profile4 ∧ flag = true) ∧
    (select p q flag = some .original ↔ (p = profile ∨ p = profile4) ∧ q = p ∧ flag = false) := by
  cases flag <;> by_cases rule : p = profile4
  · simp [select,rule]
  · by_cases legacy : p = profile <;> simp [select,rule,legacy]
  · subst p
    -- Each recognized profile closes the entire proposition, including
    -- exclusivity against the other preparations.
    by_cases contracts : q = finiteContracts
    · subst q; simp (config := { decide := true })
    by_cases models : q = contractModels
    · subst q; simp (config := { decide := true })
    by_cases symbolic : q = symbolicModels
    · subst q; simp (config := { decide := true })
    by_cases joined_reads : q = joinedReads
    · subst q; simp (config := { decide := true })
    by_cases branch_reads : q = branchReads
    · subst q; simp (config := { decide := true })
    by_cases frame_reads : q = frameReads
    · subst q; simp (config := { decide := true })
    by_cases signed_ranges : q = signedRanges
    · subst q; simp (config := { decide := true })
    by_cases offset_frames : q = offsetFrames
    · subst q; simp (config := { decide := true })
    by_cases halves : q = contiguous
    · subst q; simp (config := { decide := true })
    by_cases push : q = guardedPush
    · subst q; simp (config := { decide := true })
    by_cases host : q = hostEquality
    · subst q; simp (config := { decide := true })
    by_cases crypto : q = cryptoEquality
    · subst q; simp (config := { decide := true })
    by_cases ctor : q = closedConstructor
    · subst q; simp (config := { decide := true })
    by_cases joined : q = guardedData
    · subst q; simp (config := { decide := true })
    by_cases records : q = recordCases
    · subst q; simp (config := { decide := true })
    by_cases finite : q = finiteCollections
    · subst q; simp (config := { decide := true })
    by_cases equality : q = constructorEquality
    · subst q; simp (config := { decide := true })
    by_cases sequences : q = recordSequences
    · subst q; simp (config := { decide := true })
    by_cases closed_store : q = closedStore
    · subst q; simp (config := { decide := true })
    by_cases record_paths : q = recordPaths
    · subst q; simp (config := { decide := true })
    by_cases structural_wf : q = structuralWf
    · subst q; simp (config := { decide := true })
    by_cases fold_step : q = foldStep
    · subst q; simp (config := { decide := true })
    by_cases map_cancel : q = mapCancel
    · subst q; simp (config := { decide := true })
    by_cases map_updates : q = mapUpdates
    · subst q; simp (config := { decide := true })
    by_cases record_concat : q = recordConcat
    · subst q; simp (config := { decide := true })
    by_cases vector_slice : q = vectorSlice
    · subst q; simp (config := { decide := true })
    by_cases field_slice : q = fieldSlice
    · subst q; simp (config := { decide := true })
    by_cases big_integers : q = bigIntegers
    · subst q; simp (config := { decide := true })
    simp [select, *]
  · simp [select,rule]

structure Prepare (G : Type) where
  /-- Trusted results from Ukehi and the empty-context True goal. The
  routing theorem assumes the soundness of both contract projections. -/
  contractCases : G → Bool
  contractModels : G → Bool
  truth : G
  /-- Whether the regenerated obligation contains symbolic model facts.
  Their derivation, and the erasure of those facts and binders below,
  are trusted Ukehi operations. Neither comes from the certificate. -/
  hasSymbolic : G → Bool
  ordinary : G → G
  normal : G → Option G
  adjacent : G → Option G
  push : G → Option G
  host : G → Option G
  crypto : G → Option G
  ctor : G → Option G
  guarded : G → Option G
  records : G → Option G
  finite : G → Option G
  equality : G → Option G
  sequences : G → Option G
  closed_store : G → Option G
  record_paths : G → Option G
  structural_wf : G → Option G
  fold_step : G → Option G
  map_cancel : G → Option G
  map_updates : G → Option G
  record_concat : G → Option G
  joined_reads : G → Option G
  branch_reads : G → Option G
  vector_slice : G → Option G
  field_slice : G → Option G
  frame_reads : G → Option G
  big_integers : G → Option G
  signed_ranges : G → Option G
  offset_frames : G → Option G

/-- The profile selects the input to preparation. Only the symbolic route
may use the extra hypotheses of the original, digest-bound obligation. -/
def input (p : Prepare G) (g : G) (m : Mode) : G :=
  if m = .symbolic then g else p.ordinary g

def prepare (p : Prepare G) (g : G) : Mode → Option G
  | .symbolic => if p.hasSymbolic g then p.normal g else none
  | .contracts => if p.contractCases g then some p.truth else none
  | .models => if p.contractModels g then some p.truth else none
  | .original => some g
  | .prepared => p.normal g
  | .halves => p.adjacent g
  | .push => p.push g
  | .host => p.host g
  | .crypto => p.crypto g
  | .ctor => p.ctor g
  | .guarded => p.guarded g
  | .records => p.records g
  | .finite => p.finite g
  | .equality => p.equality g
  | .sequences => p.sequences g
  | .closed_store => p.closed_store g
  | .record_paths => p.record_paths g
  | .structural_wf => p.structural_wf g
  | .fold_step => p.fold_step g
  | .map_cancel => p.map_cancel g
  | .map_updates => p.map_updates g
  | .record_concat => p.record_concat g
  | .joined_reads => p.joined_reads g
  | .branch_reads => p.branch_reads g
  | .vector_slice => p.vector_slice g
  | .field_slice => p.field_slice g
  | .frame_reads => p.frame_reads g
  | .big_integers => p.big_integers g
  | .signed_ranges => p.signed_ranges g
  | .offset_frames => p.offset_frames g

def target (p : Prepare G) (g : G) (m : Mode) : Option G :=
  prepare p (input p g m) m

theorem ordinary_route (p : Prepare G) (g : G) (m : Mode) (h : m ≠ .symbolic) :
    target p g m = prepare p (p.ordinary g) m := by
  simp [target,input,h]

/-- A rules-2 goal satisfying either contract predicate requires the
corresponding profile, even if a different route has a valid witness. -/
def authorize (version : String) (p : Prepare G) (g : G) (m : Mode) : Option Unit :=
  if (version = profile4 ∧ p.contractCases g = true ∧ m ≠ .contracts) ∨
     (version = profile4 ∧ p.contractModels g = true ∧ m ≠ .models) then none else some ()

theorem authorized (v : String) (p : Prepare G) (g : G) (m : Mode) :
    authorize v p g m = some () ↔
      (v = profile4 → p.contractCases g = true → m = .contracts) ∧
      (v = profile4 → p.contractModels g = true → m = .models) := by
  simp [authorize]

theorem finite_route (p : Prepare G) (g goal : G) (v q : String) (flag : Bool) :
    (select v q flag = some .contracts ∧ target p g .contracts = some goal) ↔
      v = profile4 ∧ q = finiteContracts ∧ flag = true ∧ p.contractCases (p.ordinary g) = true ∧ p.truth = goal := by
  rw [(selected v q flag).1]
  cases h : p.contractCases (p.ordinary g) <;> simp [target,input,prepare,h,and_assoc]

theorem model_route (p : Prepare G) (g goal : G) (v q : String) (flag : Bool) :
    (select v q flag = some .models ∧ target p g .models = some goal) ↔
      v = profile4 ∧ q = contractModels ∧ flag = true ∧ p.contractModels (p.ordinary g) = true ∧ p.truth = goal := by
  rw [(selected v q flag).2.1]
  cases h : p.contractModels (p.ordinary g) <;> simp [target,input,prepare,h,and_assoc]

/-- A symbolic witness must check the normal preparation of the full
regenerated goal. The concrete contract projections take priority. -/
theorem symbolic_route (p : Prepare G) (g goal : G) (v q : String) (flag : Bool) :
    (select v q flag = some .symbolic ∧ authorize v p g .symbolic = some () ∧
      target p g .symbolic = some goal) ↔
      v = profile4 ∧ q = symbolicModels ∧ flag = true ∧
      p.contractCases g = false ∧ p.contractModels g = false ∧
      p.hasSymbolic g = true ∧ p.normal g = some goal := by
  rw [(selected v q flag).2.2.1]
  by_cases h : v = profile4 <;> cases hs : p.hasSymbolic g <;>
    simp [h,authorize,target,input,prepare,hs,and_assoc]

theorem conflicting_routes (p : Prepare G) (g : G) (m : Mode)
    (hc : p.contractCases g = true) (hm : p.contractModels g = true) :
    authorize profile4 p g m ≠ some () := by
  intro ok
  obtain ⟨c, d⟩ := (authorized _ _ _ _).mp ok
  have impossible := (c rfl hc).symm.trans (d rfl hm)
  contradiction

/-- Whether a certificate multiplies rows, by its translation, a component or a step. -/
def lifted (c : Cert) : Bool :=
  c.translation == .liftedProducts || c.parts.contains .liftedProducts ||
    c.steps.contains (.by .liftedProducts)

/-- Model successful replay. Only the big integer route admits lifted products. The
post-routing checker still compares all four fields, canonical bytes, branch counts and
arithmetic witnesses. -/
def replay (read : Bytes → Option Cert) (p : Prepare G) (r : Regenerate G)
    (kernel : Matrix → Weights → Bool) (e : Expected) (g : G) (bytes : Bytes) : Option Unit := do
  let c ← read bytes
  let m ← select e.profile c.profile c.prepared
  authorize e.profile p g m
  guard (m = .big_integers ∨ lifted c = false)
  let goal ← target p g m
  accept read canonical r kernel {e with profile := c.profile} goal bytes

theorem routed (read : Bytes → Option Cert) (p : Prepare G) (r : Regenerate G)
    (kernel : Matrix → Weights → Bool) (e : Expected) (g : G) (bytes : Bytes)
    (ok : replay read p r kernel e g bytes = some ()) :
    ∃ c : Cert, ∃ m goal bs, select e.profile c.profile c.prepared = some m ∧ target p g m = some goal ∧
      (e.profile = profile4 → p.contractCases g = true → m = .contracts) ∧
      (e.profile = profile4 → p.contractModels g = true → m = .models) ∧
      (lifted c = true → m = .big_integers) ∧
      c.base = e.base ∧ c.id = e.id ∧ c.goal = e.goal ∧
      Accepted read canonical r kernel {e with profile := c.profile} goal bytes c bs := by
  simp only [replay, bind, Option.bind_eq_some_iff] at ok
  obtain ⟨c,decoded,m,route,⟨⟩,guarded,⟨⟩,products,goal,prepared,ok⟩ := ok
  obtain ⟨other,bs,checked⟩ := accepted _ _ _ _ _ _ _ ok
  have same : c = other := Option.some.inj (decoded.symm.trans checked.decoded)
  subst other
  have base := congrArg Expected.base checked.identity
  have id := congrArg Expected.id checked.identity
  have statement := congrArg Expected.goal checked.identity
  obtain ⟨casesGuard,modelsGuard⟩ := (authorized _ _ _ _).mp guarded
  have only : lifted c = true → m = .big_integers := by
    intro uses
    simpa [guard,uses] using products
  exact ⟨c,m,goal,bs,route,prepared,casesGuard,modelsGuard,only,base,id,statement,checked⟩

end NativeProof.EvidencePreparation
