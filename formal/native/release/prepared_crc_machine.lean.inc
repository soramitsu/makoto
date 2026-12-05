import PreparedCrcReturn
import CrcFullRead
import PreparedAssign

namespace Norito.Release.PreparedCrcMachine
open SpanHeap PreparedCrcReturn
open CrcReadLaneTail (Regs)

/-- The signed writer's BL is relocated by the same slide as the CRC routine. -/
def callWord : Nat := CALL_WORD
def callPC : Nat := CALL_SITE
def targetPC : Nat := CALL_TARGET
def continuation (slide : W) : W := slide + BitVec.ofNat 64 (callPC+4)

theorem linkedTarget (slide : W) :
    callWord / 2^26 = 37 ∧
    slide + BitVec.ofNat 64 callPC + (BitVec.ofNat 26 callWord).signExtend 64 * 4 =
      slide + BitVec.ofNat 64 targetPC := by
  refine ⟨by decide,?_⟩
  rw [BitVec.add_assoc]
  rfl

/-- D8–D11 hold the low 64 bits of the incoming physical vector registers. -/
def savedBank (regs : Regs) (r : Nat) : W := (regs.v r).setWidth 64

def post (q : PreparedFrame.Request) (h : Heap) (sp : Int) (regs : Regs) : Memory :=
  CrcReadEntry.save (physical q.dst (initial q h)) sp (savedBank regs)

/-- One execution at the actual call, on the post-write caller heap and return PC. -/
def nativeReturn (q : PreparedFrame.Request) (h : Heap) (sp : Int) (slide : W) (regs : Regs) (ret : W) :=
  ∃ a, PreparedCrcCall.captured q h=some a ∧ a.x0=0 ∧
    CrcFullRead.Execution (physical q.dst (initial q h)) a.x1 a.x2.toNat sp (continuation slide)
      (savedBank regs) regs ret

theorem executed (q : PreparedFrame.Request) (h : Heap) (sp : Int) (slide : W) (regs : Regs)
    (mapped : q.dst.toNat+q.cap.toNat<2^64 ∧ q.src.toNat+65544<2^64)
    (separate : q.src.toNat+65544≤q.dst.toNat ∨ q.dst.toNat+q.cap.toNat≤q.src.toNat)
    (schema : PreparedSeal.ready q.dst q.cap q.schema 16) (stack : privateStack q sp)
    (yes : PreparedFrame.admitted q h) :
    ∃ ret, nativeReturn q h sp slide regs ret ∧ ret=CrcCopyResult.checksum (PreparedFrame.sourceData q h) := by
  let orig := physical q.dst (initial q h)
  obtain ⟨a,site,mode,bytes⟩ := PreparedCrcCall.input q h mapped separate schema yes orig
    (visible q.dst sp) (initial q h) (entered q.dst (initial q h) sp) (loanVisible q sp mapped.1 stack)
  have ⟨bound,privateLoan⟩ := window q h sp mapped.1 schema yes stack a site
  obtain ⟨ret,run,_,value⟩ := CrcFullRead.fromCall orig a.x1 a.x2.toNat sp (continuation slide)
    (savedBank regs) regs (by omega) privateLoan
  exact ⟨ret,⟨a,site,mode,run⟩,value.trans (congrArg CrcCopyResult.checksum bytes)⟩

/-- Every admitted frame has a physical helper return, and every such return produces
    the exact signed frame on the original caller heap. Rejection takes no CRC premise. -/
theorem encode (q : PreparedFrame.Request) (h : Heap) (sp : Int) (slide : W) (regs : Regs)
    (mapped : q.dst.toNat+q.cap.toNat<2^64 ∧ q.src.toNat+65544<2^64)
    (separate : q.src.toNat+65544≤q.dst.toNat ∨ q.dst.toNat+q.cap.toNat≤q.src.toNat)
    (schema : PreparedSeal.ready q.dst q.cap q.schema 16) (stack : privateStack q sp) :
    (∃ ret, PreparedFrame.admitted q h → nativeReturn q h sp slide regs ret ∧
      ret=CrcCopyResult.checksum (PreparedFrame.sourceData q h)) ∧
    ∀ ret, (PreparedFrame.admitted q h → nativeReturn q h sp slide regs ret) →
      complete q h (resumed q.dst sp ret (post q h sp regs)) := by
  constructor
  · by_cases yes : PreparedFrame.admitted q h
    · obtain ⟨ret,ran⟩ := executed q h sp slide regs mapped separate schema stack yes
      exact ⟨ret,fun _ => ran⟩
    · exact ⟨0,fun admitted => False.elim (yes admitted)⟩
  · intro ret run
    apply PreparedCrcReturn.outcome q h sp mapped separate schema stack ret _
    intro yes
    obtain ⟨a,site,_,executedCode⟩ := run yes
    obtain ⟨bound,separated⟩ := window q h sp mapped.1 schema yes stack a site
    exact ⟨a,site,CrcFullRead.refines executedCode (by omega) separated⟩

/-- Start at an arbitrary input slice. Whenever native UTF-8 assignment succeeds,
    every execution of the linked checksum returns to the writer and the public
    sequence produces the wire image of that original slice. -/
theorem assigned (q : PreparedFrame.Request) (h after : Heap) (desc : W) (sp : Int) (slide : W) (regs : Regs)
    (abi : PreparedAssign.assignmentABI h desc q.src)
    (assign : TextAssignResult.Execution h (PreparedAssign.inputBase h desc) q.src (PreparedAssign.inputSize h desc) true after)
    (mapped : q.dst.toNat+q.cap.toNat<2^64 ∧ q.src.toNat+65544<2^64)
    (separate : PreparedAssign.apart q.dst q.cap.toNat q.src 65544)
    (schemaSeparate : PreparedAssign.apart q.schema 16 q.src 65544)
    (schema : PreparedSeal.ready q.dst q.cap q.schema 16) (stack : privateStack q sp) :
    let fits := PreparedAssign.fits q (PreparedAssign.inputSize h desc)
    (∃ ret, fits → nativeReturn q after sp slide regs ret ∧
      ret=CrcCopyResult.checksum (PreparedAssign.originalData h desc)) ∧
    ∀ ret, (fits → nativeReturn q after sp slide regs ret) →
      PreparedAssign.observation q h after desc (resumed q.dst sp ret (post q after sp regs)) := by
  have yes := PreparedAssign.admission q h after desc abi assign
  have input := (PreparedAssign.originalPayload q h after desc abi assign).2
  have sep : q.src.toNat+65544≤q.dst.toNat ∨ q.dst.toNat+q.cap.toNat≤q.src.toNat := Or.symm separate
  dsimp only
  constructor
  · obtain ⟨ret,value⟩ := (encode q after sp slide regs mapped sep schema stack).1
    refine ⟨ret,fun fits => ?_⟩
    rw [←input]
    exact value (yes.mpr fits)
  · intro ret actual
    apply PreparedAssign.encoded q h after desc _ abi assign mapped separate schemaSeparate schema
    intro fits
    obtain ⟨a,site,_,exec⟩ := actual fits
    have admitted := yes.mpr fits
    obtain ⟨bound,apart⟩ := window q after sp mapped.1 schema admitted stack a site
    exact fromReturn q after sp mapped.1 schema admitted stack a site ret _ (CrcFullRead.refines exec (by omega) apart)

/-- Observable stages when a client calls the encoder only after successful Text assignment. -/
inductive WriteStatus where
  | invalidText
  | refusedFrame
  | sealed (crc : W)
  deriving DecidableEq

/-- The assignment result controls whether the encoder is called. A refused writer never
    calls the CRC. The accepting path carries the physical X0 value from the entered call. -/
inductive GuardedCalls (q : PreparedFrame.Request) (h : Heap) (desc : W)
    (sp : Int) (slide : W) (regs : Regs) : Heap → WriteStatus → Prop where
  | invalid {after} :
    TextAssignResult.Execution h (PreparedAssign.inputBase h desc) q.src
      (PreparedAssign.inputSize h desc) false after → GuardedCalls q h desc sp slide regs after .invalidText
  | refused {after} :
    TextAssignResult.Execution h (PreparedAssign.inputBase h desc) q.src
      (PreparedAssign.inputSize h desc) true after → ¬ PreparedFrame.admitted q after →
    GuardedCalls q h desc sp slide regs after .refusedFrame
  | sealed {after ret} :
    TextAssignResult.Execution h (PreparedAssign.inputBase h desc) q.src
      (PreparedAssign.inputSize h desc) true after → PreparedFrame.admitted q after →
    nativeReturn q after sp slide regs ret → GuardedCalls q h desc sp slide regs after (.sealed ret)

/-- The wire, result registers, and heap are observed only on paths that execute the writer. -/
def inputObservation (q : PreparedFrame.Request) (h after : Heap) (desc : W) (sp : Int)
    (regs : Regs) : WriteStatus → Prop
  | .invalidText => ¬ PreparedAssign.validInput h desc ∧ after = h
  | .refusedFrame => PreparedAssign.validInput h desc ∧ ¬ PreparedAssign.fits q (PreparedAssign.inputSize h desc) ∧
    PreparedAssign.observation q h after desc (resumed q.dst sp 0 (post q after sp regs))
  | .sealed crc => PreparedAssign.validInput h desc ∧ PreparedAssign.fits q (PreparedAssign.inputSize h desc) ∧
    crc = CrcCopyResult.checksum (PreparedAssign.originalData h desc) ∧
    PreparedAssign.observation q h after desc (resumed q.dst sp crc (post q after sp regs))

/-- Every input descriptor on the ABI domain has an execution. On every execution,
    original length, UTF-8, alignment and capacity select the outcome. A failed
    assignment preserves the entire original heap. A size refusal preserves the
    post-assignment heap. A successful frame contains the original source bytes. -/
theorem fromInput (q : PreparedFrame.Request) (h : Heap) (desc : W) (sp : Int) (slide : W) (regs : Regs)
    (abi : PreparedAssign.assignmentABI h desc q.src)
    (mapped : q.dst.toNat+q.cap.toNat<2^64 ∧ q.src.toNat+65544<2^64)
    (separate : PreparedAssign.apart q.dst q.cap.toNat q.src 65544)
    (schemaSeparate : PreparedAssign.apart q.schema 16 q.src 65544)
    (schema : PreparedSeal.ready q.dst q.cap q.schema 16) (stack : privateStack q sp) :
    (∃ after result, GuardedCalls q h desc sp slide regs after result) ∧
    ∀ after result, GuardedCalls q h desc sp slide regs after result →
      inputObservation q h after desc sp regs result := by
  obtain ⟨possible,decision⟩ := PreparedAssign.assigned h desc q.src abi
  constructor
  · obtain ⟨ok,after,execution⟩ := possible
    cases ok with
    | false => exact ⟨after,.invalidText,.invalid execution⟩
    | true =>
      by_cases admits : PreparedFrame.admitted q after
      · have fits := (PreparedAssign.admission q h after desc abi execution).mp admits
        obtain ⟨ret,ran⟩ := (assigned q h after desc sp slide regs abi execution mapped separate
          schemaSeparate schema stack).1
        exact ⟨after,.sealed ret,.sealed execution admits (ran fits).1⟩
      · exact ⟨after,.refusedFrame,.refused execution admits⟩
  · intro after result ran
    cases ran with
    | invalid execution =>
      have facts := decision false after execution
      exact ⟨fun valid => Bool.noConfusion (facts.1.mpr valid), facts.2.1 rfl⟩
    | refused execution rejects =>
      have valid := (decision true after execution).1.mp rfl
      have noFit := fun fit => rejects ((PreparedAssign.admission q h after desc abi execution).mpr fit)
      have endState := (assigned q h after desc sp slide regs abi execution mapped separate
        schemaSeparate schema stack).2
      exact ⟨valid,noFit,endState 0 (fun fit => False.elim (noFit fit))⟩
    | @sealed ret execution admits actual =>
      have valid := (decision true after execution).1.mp rfl
      have fit := (PreparedAssign.admission q h after desc abi execution).mp admits
      have endState := (assigned q h after desc sp slide regs abi execution mapped separate
        schemaSeparate schema stack).2 ret (fun _ => actual)
      obtain ⟨a,site,_,trace⟩ := actual
      obtain ⟨bound,apart⟩ := window q after sp mapped.1 schema admits stack a site
      obtain ⟨regs',whereAt,_,bytes⟩ := PreparedCrcCall.input q after mapped (Or.symm separate) schema admits
        (physical q.dst (initial q after)) (visible q.dst sp) (initial q after)
        (entered q.dst (initial q after) sp) (loanVisible q sp mapped.1 stack)
      have same := Option.some.inj (site.symm.trans whereAt)
      subst regs'
      have checksum := CrcFullRead.value trace (by omega) apart
      exact ⟨valid,fit,checksum.trans ((congrArg CrcCopyResult.checksum bytes).trans
        (congrArg CrcCopyResult.checksum (PreparedAssign.originalPayload q h after desc abi execution).2)),endState⟩

/-- The decision uses only the original input, wire layout and capacity. -/
noncomputable def expectedStatus (q : PreparedFrame.Request) (h : Heap) (desc : W) : WriteStatus := by
  classical
  exact if PreparedAssign.validInput h desc then
    if PreparedAssign.fits q (PreparedAssign.inputSize h desc) then
      .sealed (CrcCopyResult.checksum (PreparedAssign.originalData h desc))
    else .refusedFrame
  else .invalidText

theorem exactStatus (q : PreparedFrame.Request) (h after : Heap) (desc : W) (sp : Int) (regs : Regs)
    (result : WriteStatus) (observed : inputObservation q h after desc sp regs result) :
    result = expectedStatus q h desc := by
  classical
  cases result with
  | invalidText => simp [expectedStatus,observed.1]
  | refusedFrame => simp [expectedStatus,observed.1,observed.2.1]
  | sealed crc => simp [expectedStatus,observed.1,observed.2.1,observed.2.2.1]

#print axioms fromInput
#print axioms exactStatus
#print axioms encode
#print axioms assigned
open Lean in
run_cmd do
  let allowed ← collectAxioms ``PreparedFrame.outcome
  let assignment ← collectAxioms ``PreparedAssign.encoded
  for th in [``linkedTarget,``executed,``encode,``assigned,``fromInput,``exactStatus] do
    for ax in ← collectAxioms th do
      unless allowed.contains ax || assignment.contains ax do throwError "unexpected physical frame execution axiom {ax}"
end Norito.Release.PreparedCrcMachine
