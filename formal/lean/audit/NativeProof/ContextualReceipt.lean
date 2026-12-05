import audit.NativeProof.MixedReceipt
import audit.NativeProof.ContextSubstitution

namespace NativeProof.ContextualReceipt
open EvidenceReplay

/-- Source identities of the two equalities and the five-argument application on a
failed-writer path. The length argument is interpreted at the original call site. -/
structure Site where
  decls : List (Nat × String)
  count : Nat
  aliasAt : Nat
  branchAt : Nat
  alias : Nat
  record : Nat
  field : String
  test : Nat
  bit : Bool
  moduleName : String
  functionName : String
  before : Nat
  after : Nat
  original : Nat
  output : Nat
  deriving Repr

def matchesSite (s : Site) : Bool := decide (
  s.aliasAt < s.branchAt ∧ s.branchAt < s.count ∧
  (s.decls.map Prod.fst).Nodup ∧ s.decls.lookup s.record = some "MakotoPkg.m_encoder.T_Writer" ∧
  s.decls.lookup s.alias = some "Bool" ∧ s.decls.lookup s.original = some "List Int" ∧
  s.field = "f_failed" ∧ s.test = s.alias ∧ s.bit = true ∧
  s.moduleName = "encoder" ∧ s.functionName = "write_state" ∧
  s.before = s.record ∧ s.after = s.record ∧ s.output = s.original)

/-- Interpret the actual projection as a Boolean value. Learning its defining
equality allows the ordered context simplifier to rewrite the later branch test. -/
theorem learned_guard (bs : Nat → Bool) (k : Nat) (field : Bool)
    (read : bs k = field) (branch : bs k = true) : field = true := by
  let outer : ContextSubstitution.Outer := fun _ => true
  let empty : ContextSubstitution.Subst Bool := fun _ => none
  have valid : ContextSubstitution.Valid outer empty bs := by intro _ _ h; cases h
  have rewrite := ContextSubstitution.premise_rewrite outer
    (ContextSubstitution.learnEqual outer empty (.var k) (.const field)) bs
    (ContextSubstitution.learnEqual_valid outer bs empty valid (.var k) (.const field) read)
    (.equal (.var k) (.const true))
  have rewritten := rewrite.mpr branch
  simpa [outer,empty,ContextSubstitution.Premise.rewriteWith,ContextSubstitution.Premise.holds,
    ContextSubstitution.learnedRelation,ContextSubstitution.rewrite,ContextSubstitution.learnEqual,
    ContextSubstitution.remember,ContextSubstitution.copyable,ContextSubstitution.eval] using rewritten

def route : Regenerate Site where
  leaf := fun tag s => if tag = .contextual ∧ matchesSite s = true then some [[[-1]]] else none
  tree := fun _ _ _ => none
  components := fun _ _ => none
  pruned := fun _ _ => none

def replay (s : Site) (kernel : DirectAffineGoal.Kernel) (kf : Nat)
    (read : Bytes → Option Cert) (expected : Expected) (bytes : Bytes) :=
  accept read EvidenceWire.canonical route (MixedReceipt.invoke kernel kf) expected s bytes

theorem selected (s : Site) (c : Cert) (ms : List Matrix) (h : regen route s c = some ms) :
    c.translation = .contextual ∧ matchesSite s = true ∧ ms = [[[-1]]] := by
  cases tag : EvidenceSource.kind c.translation <;>
    simp only [regen,tag,route, Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  case tree => obtain ⟨_,_,_,_,_,_,bad⟩ := h; cases bad
  case pruned => obtain ⟨_,_,_,_,_,_,bad⟩ := h; cases bad
  case components => obtain ⟨_,_,_,_,_,bad,_⟩ := h; cases bad
  case leaf =>
    obtain ⟨_,_,_,_,_,_,ok⟩ := h
    split at ok <;> simp_all

/-- The defining equation of the actual generated write-state predicate supplies
the failed branch below. The two original hypotheses determine which branch holds. -/
theorem checked_bytes (s : Site) (kernel : DirectAffineGoal.Kernel) (kf : Nat)
    (decode : Bytes → Option Cert) (expected : Expected) (bytes : Bytes)
    (ok : replay s kernel kf decode expected bytes = some ())
    (writers : Nat → W) (booleans : Nat → Bool) (lists : Nat → List Int) (lengthFlag : Bool)
    (failed : W → Bool) (writeState : W → W → List Int → List Int → Bool → Prop)
    (failedCase : ∀ w out flag, failed w = true → writeState w w out out flag)
    (read : booleans s.alias = failed (writers s.record)) (taken : booleans s.test = s.bit) :
    writeState (writers s.before) (writers s.after) (lists s.original) (lists s.output) lengthFlag := by
  obtain ⟨c,ms,success,_,_⟩ := EvidenceWire.serialized _ _ _ _ _ _ ok
  have site := (selected s c ms success.regenerated).2.1
  simp only [matchesSite,decide_eq_true_eq] at site
  obtain ⟨_,_,_,_,_,_,_,same,branch,_,_,before,after,out⟩ := site
  rw [before,after,out]
  apply failedCase
  apply learned_guard booleans s.alias _ read
  simpa only [same,branch] using taken

end NativeProof.ContextualReceipt
