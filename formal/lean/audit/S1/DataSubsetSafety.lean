import DataSubsetFault
import DataSubsetCert
import DataPackage

/-! Compose independently checked rows in the unmodified call machine.
    The caller may be partial. The budget, input stream and replay fuel
    are arbitrary. Each part retains bodies needed by its own calls. -/
namespace Makoto.S1.Raw.Full.Goal.Subset
open Schema
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable {p : Program} {keep : Nat → Bool} {bs : List UInt8}
  {parts : List (List Nat)} {slots : List Nat} {test : Program → Obligation → Bool}

/-- Check each projected program independently, allowing overlaps but
    requiring every defined slot to occur in at least one part. -/
def cover (p : Program) (parts : List (List Nat)) : Bool :=
  !parts.isEmpty && parts.all (fun ids => !ids.isEmpty &&
    ids.all (fun i => p.fns[i]?.any (·.body.isSome)) && check p ids.contains) &&
  p.fns.zipIdx.all (fun (f,i) => f.body.isNone || parts.any (·.contains i))

def verifyCover (bs : List UInt8) (parts : List (List Nat))
    (test : Program → Obligation → Bool) : Bool :=
  (readCore bs).any fun p => Laws.modeled p id && cover p parts &&
    parts.all fun ids => allRows p ids (test p)

variable [Meaning]

def Safe (p : Program) (keep : Nat → Bool) : Prop :=
  ∀ i, keep i = true → ∀ f code args input, p.fns[i]? = some f → f.body = some code →
    Static.Admissible p f args → Requires p f args → ∀ b n,
    (∃ out, Calls.enter p i args b n input = .success out ∧
      Promises p f args out.memory.live.store out.value ∧ Calls.Ensures p i args b n out input) ∨
    ∃ site ticks, Calls.enter p i args b n input = .rejected .limit site ticks

theorem safe (ok : check p keep = true) (proofs : AllGoals p keep) : Safe p keep := by
  intro i yes f code args stream index body good pre b n
  have valid := settled ok proofs
  simp only [check,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨layout,accepted⟩,levels⟩,_⟩ := ok
  have requirements := (Requires.withLayout (p := p) (q := program p keep) rfl layout f args).mp pre
  have total := Package.correctOfSettled accepted levels valid
  rcases (total i f code args stream (kept index yes) body (admissible good) requirements).1 b n with
    ⟨out,ran,post,_⟩ | ⟨site,ticks,stop⟩
  · have result := Calls.Extend.enter (extension p keep) ran
    exact .inl ⟨out,result,(Promises.withLayout (p := p) (q := program p keep) rfl layout f args _ _).mpr post,
      Calls.ensured result⟩
  · exact .inr ⟨site,ticks,Calls.Extend.enterFault (extension p keep) (by decide) stop⟩

theorem safetyFromBytes (read : decodeAll bs = some p) (ok : check p keep = true) :
    (∀ q, Represents bs q ↔ q = p) ∧ (AllGoals p keep → Safe p keep ∧ Correct p keep) :=
  ⟨uniqueAt read,fun goals => ⟨safe ok goals,correct ok goals⟩⟩

theorem combine (ok : cover p parts = true)
    (valid : ∀ ids ∈ parts, AllGoals p ids.contains) : Package.Correct p := by
  intro i f code vs stream slot body good pre
  obtain ⟨someParts,all⟩ := Bool.and_eq_true_iff.mp ok
  have checks := (Bool.and_eq_true_iff.mp someParts).2
  have lookup := List.all_eq_true.mp all (f,i) (List.mk_mem_zipIdx_iff_getElem?.mpr slot)
  have selected : parts.any (·.contains i) = true := by simpa [body] using lookup
  obtain ⟨ids,mem,hit⟩ := List.any_eq_true.mp selected
  have checked := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp checks ids mem)).2
  exact ⟨safe checked (valid ids mem) i hit f code vs stream slot body good pre,
    fun finite => correct checked (valid ids mem) i hit f code slot body finite vs good pre stream⟩

theorem whole (read : decodeAll bs = some p) (ok : cover p parts = true) :
    (∀ q, Represents bs q ↔ q = p) ∧
    (AllGoals p (fun _ => true) → Package.Correct p) := by
  refine ⟨uniqueAt read,fun valid => combine ok ?_⟩
  exact fun _ _ i _ => valid i rfl

omit [Meaning] in
theorem certifiedCover
    (sound : ∀ (p : Program) [m : Meaning], Follows p m → ∀ g, test p g = true → g.Valid p)
    (ok : verifyCover bs parts test = true) :
    ∃ p, (∀ q, Represents bs q ↔ q = p) ∧ (∃ m, Follows p m) ∧
      ∀ [m : Meaning], Follows p m → Package.Correct p := by
  obtain ⟨p,read,passed⟩ := (Option.any_eq_true ..).mp ok
  rw [readExact] at read
  simp only [Bool.and_eq_true] at passed
  obtain ⟨⟨model,checked⟩,rows⟩ := passed
  exact ⟨p,uniqueAt read,Laws.existsMeaning model,fun follows => combine checked fun ids mem =>
    discharge (sound p follows) (List.all_eq_true.mp rows ids mem)⟩

omit [Meaning] in
theorem Scalar.covered (ok : verifyCover bs parts (fun _ => Scalar.accepts) = true) :
    ∃ p, (∀ q, Represents bs q ↔ q = p) ∧ (∃ m, Follows p m) ∧
      ∀ [m : Meaning], Follows p m → Package.Correct p :=
  certifiedCover (fun _ _ _ _ => Scalar.valid) ok

#print axioms safetyFromBytes
#print axioms whole
#print axioms certifiedCover
#print axioms Scalar.covered
end Makoto.S1.Raw.Full.Goal.Subset
