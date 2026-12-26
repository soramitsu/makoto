import GateRandom

/-! A finite prefix of the draw loop in gate. The runner can be resumed
    when replies run out. A successful draw never inspects its unused tail.
    The only premise about a consumed reply is Host.Admitted. -/
namespace Makoto.S1.GateLoop
open Host GateRandom
set_option autoImplicit false

variable {X : Type}

def initial : State := ⟨0,[0]⟩
def One (s : State) : Prop := Seq.len (integers s.buf) = 1
def byte (bs : Bytes) : Int := Seq.get (integers bs) 0
def advance (inputs : X) : State → Reply → State := applyReply (request 1 inputs)
def accepts (s : State) : Bool := s.status == 0 && byte s.buf != 0

inductive Outcome where
  | waiting (s : State)
  | returned (x : Int) (s : State) (unused : List Reply)

def run (inputs : X) (s : State) : List Reply → Outcome
  | [] => .waiting s
  | r::rs =>
    let t := advance inputs s r
    if accepts t then .returned (byte t.buf) t rs else run inputs t rs

/-- Admissibility follows the consumed prefix. After a break, later
    replies are neither inspected nor constrained. -/
def admitted (obs : Observe X) (inputs : X) (s : State) : List Reply → Prop
  | [] => True
  | r::rs => Admitted obs (request 1 inputs) s r ∧
      (accepts (advance inputs s r) = false → admitted obs inputs (advance inputs s r) rs)

/-- An error can overwrite the byte. It never licenses a return. -/
def Retry (r : Reply) : Prop :=
  (-4095 ≤ r.status ∧ r.status ≤ -1) ∨ (r.status = 0 ∧ byte r.written = 0)

/-- All previous iterations had an admitted reply, retried, and kept a
    one-byte buffer. Every intermediate state is the actual host update. -/
inductive Waiting (obs : Observe X) (inputs : X) : State → List Reply → State → Prop where
  | nil {s} : One s → Waiting obs inputs s [] s
  | cons {s r rs t} : One s → Admitted obs (request 1 inputs) s r → Retry r →
      Waiting obs inputs (advance inputs s r) rs t → Waiting obs inputs s (r::rs) t

variable {obs : Observe X} {inputs : X} {s t : State} {rs : List Reply}

theorem Waiting.width (h : Waiting obs inputs s rs t) : One t := by
  induction h with
  | nil one => exact one
  | cons _ _ _ _ ih => exact ih

theorem Waiting.all (h : Waiting obs inputs s rs t) : ∀ r ∈ rs, Retry r := by
  induction h with
  | nil => simp
  | cons _ _ again _ ih =>
    intro r inside
    rcases List.mem_cons.mp inside with rfl | more
    · exact again
    · exact ih _ more

/-- A return precisely identifies the successful reply and the suffix
    after it. In particular the result is the byte the host actually wrote. -/
def Progress (obs : Observe X) (inputs : X) (s : State) (replies : List Reply) : Outcome → Prop
  | .waiting t => Waiting obs inputs s replies t
  | .returned x t tail => ∃ prior before r,
      replies = prior ++ r::tail ∧ Waiting obs inputs s prior before ∧
      Admitted obs (request 1 inputs) before r ∧ r.status = 0 ∧
      t = advance inputs before r ∧ One t ∧ x = byte r.written ∧ 1 ≤ x ∧ x ≤ 255

/-- For a one-byte draw the valid window covers the whole buffer. Even
    on an error the byte available for the next iteration is the new one. -/
theorem written (inputs : X) (r : Reply) (one : One s) :
    (advance inputs s r).buf = r.written := by
  have len : s.buf.length = 1 := by simp [One,Seq.len,integers] at one; omega
  have rest : s.buf.drop 1 = [] := List.drop_eq_nil_of_le (by omega)
  simp [advance,request,applyReply,bounds,shape,endpoints,Inside,Host.splice,len,rest]

/-- No progress premise on the host. The induction counts only the
    replies actually supplied, including errors and successful zeros. -/
theorem progress (one : One s) (ok : admitted obs inputs s rs) :
    Progress obs inputs s rs (run inputs s rs) := by
  induction rs generalizing s with
  | nil => exact Waiting.nil one
  | cons r rs ih =>
    obtain ⟨allowed,more⟩ := ok
    have wide : One (advance inputs s r) := drawLength allowed one
    have copy := written inputs r one
    have facts := hostFacts allowed
    rw [run]
    cases test : accepts (advance inputs s r) with
    | true =>
      rw [if_pos rfl]
      simp only [accepts,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at test
      have range := facts.bytes 0 (by decide) (by rw [drawLength allowed one]; decide)
      change 0 ≤ byte (advance inputs s r).buf ∧ byte (advance inputs s r).buf ≤ 255 at range
      exact ⟨[],s,r,rfl,.nil one,allowed,test.1,rfl,wide,congrArg byte copy,by omega,range.2⟩
    | false =>
      rw [if_neg (by decide)]
      have again : Retry r := by
        rcases facts.range with err | clean
        · exact .inl err
        · exact .inr ⟨clean,by
            have status : (advance inputs s r).status = 0 := clean
            simpa [accepts,status,copy] using test⟩
      have later := ih wide (more test)
      cases end' : run inputs (advance inputs s r) rs with
      | waiting t =>
        rw [end'] at later
        exact Waiting.cons one allowed again later
      | returned x t tail =>
        rw [end'] at later
        obtain ⟨prior,before,last,eq,retries,rest⟩ := later
        exact ⟨r::prior,before,last,by simp [eq],.cons one allowed again retries,rest⟩

theorem draw (ok : admitted obs inputs initial rs) :
    Progress obs inputs initial rs (run inputs initial rs) :=
  progress (by rfl) ok

/-- An admitted prefix leaves the loop waiting exactly when every reply
    warrants another iteration. -/
theorem waitingIff (one : One s) (ok : admitted obs inputs s rs) :
    (∃ t, run inputs s rs = .waiting t) ↔ ∀ r ∈ rs, Retry r := by
  have reached := progress one ok
  cases eq : run inputs s rs with
  | waiting t =>
    rw [eq] at reached
    exact ⟨fun _ => Waiting.all reached,fun _ => ⟨t,rfl⟩⟩
  | returned x t tail =>
    rw [eq] at reached
    obtain ⟨prior,before,r,rfl,_,_,status,_,_,fromReply,positive,_⟩ := reached
    constructor
    · rintro ⟨_,bad⟩; contradiction
    · intro every
      rcases every r (by simp) with err | zero <;> omega

/-- Extending a prefix can continue a waiting loop, but cannot change
    which byte a completed loop returned. -/
theorem append (inputs : X) (s : State) (rs tail : List Reply) :
    run inputs s (rs ++ tail) =
      match run inputs s rs with
      | .waiting t => run inputs t tail
      | .returned x t rest => .returned x t (rest ++ tail) := by
  induction rs generalizing s with
  | nil => rfl
  | cons r rs ih =>
    cases test : accepts (advance inputs s r) <;> simp [run,test,ih]

def zeroReply : Reply := ⟨0,[0]⟩

/-- Every finite horizon admits an all-zero prefix, with the initial
    buffer restored after each draw. No finite uniform bound suffices. -/
theorem zeros (obs : Observe X) (inputs : X) (n : Nat) :
    admitted obs inputs initial (List.replicate n zeroReply) ∧
    run inputs initial (List.replicate n zeroReply) = .waiting initial := by
  have yes : Admitted obs (request 1 inputs) initial zeroReply := by
    simp [Admitted,request,initial,zeroReply,rangeOK,bounds,shape,endpoints,Inside,deterministic,success] <;> decide
  have step : advance inputs initial zeroReply = initial := by rfl
  have wait : accepts initial = false := by rfl
  induction n with
  | zero => exact ⟨trivial,rfl⟩
  | succ n ih =>
    rw [List.replicate_succ]
    exact ⟨⟨yes,fun _ => by rw [step]; exact ih.1⟩,by simpa [run,step,wait] using ih.2⟩

/-- The first nonzero success wins even after a long wait. A later
    response need not be valid because it is never requested. -/
theorem zeroThenSuccess (obs : Observe X) (inputs : X) (n : Nat) (tail : List Reply) :
    let rs := List.replicate n zeroReply ++ (⟨0,[255]⟩ : Reply)::tail
    admitted obs inputs initial rs ∧ run inputs initial rs = .returned 255 ⟨0,[255]⟩ tail := by
  have yes : Admitted obs (request 1 inputs) initial ⟨0,[255]⟩ := by
    simp [Admitted,request,initial,rangeOK,bounds,shape,endpoints,Inside,deterministic,success] <;> decide
  have zero : Admitted obs (request 1 inputs) initial zeroReply := by
    simp [Admitted,request,initial,zeroReply,rangeOK,bounds,shape,endpoints,Inside,deterministic,success] <;> decide
  constructor
  · induction n with
    | zero =>
      exact ⟨yes,fun no => absurd no (by change true ≠ false; decide)⟩
    | succ n ih =>
      rw [List.replicate_succ,List.cons_append]
      exact ⟨zero,fun _ => ih⟩
  · rw [append,(zeros obs inputs n).2]
    rfl

private def sample : Observe Unit := fun _ _ => []

/-- A failed call can supply a nonzero byte. It must be ignored even
    when a subsequent successful call supplies zero. -/
theorem errorThenZero :
    let rs : List Reply := [⟨-4095,[19]⟩,zeroReply,⟨0,[7]⟩,⟨1,[]⟩]
    admitted sample () initial rs ∧ run () initial rs = .returned 7 ⟨0,[7]⟩ [⟨1,[]⟩] := by
  have err : Admitted sample (request 1 ()) initial ⟨-4095,[19]⟩ := by
    simp [Admitted,request,initial,rangeOK,bounds,shape,endpoints,Inside,deterministic,success] <;> decide
  have zero : Admitted sample (request 1 ()) ⟨-4095,[19]⟩ zeroReply := by
    simp [Admitted,request,zeroReply,rangeOK,bounds,shape,endpoints,Inside,deterministic,success] <;> decide
  have yes : Admitted sample (request 1 ()) initial ⟨0,[7]⟩ := by
    simp [Admitted,request,initial,rangeOK,bounds,shape,endpoints,Inside,deterministic,success] <;> decide
  exact ⟨⟨err,fun _ => ⟨zero,fun _ => ⟨yes,fun no => absurd no (by decide)⟩⟩⟩,rfl⟩

/-- The same malformed reply is refused if the loop reaches it. -/
theorem malformed :
    ¬admitted sample () initial [zeroReply,⟨1,[]⟩] ∧
    ¬admitted sample () initial [⟨0,[]⟩] ∧
    ¬admitted sample () initial [⟨-1,[1,2]⟩] := by
  simp [admitted,Admitted,request,initial,zeroReply,advance,accepts,byte,integers,
    Seq.get,applyReply,Host.splice,rangeOK,bounds,shape,endpoints,Inside,deterministic,success] <;> decide

#print axioms progress
#print axioms draw
#print axioms waitingIff
#print axioms append
#print axioms zeros
#print axioms zeroThenSuccess
#print axioms errorThenZero
#print axioms malformed
end Makoto.S1.GateLoop
