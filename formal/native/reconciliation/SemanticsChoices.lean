import DispatchProgram
import PathRows
import ConstraintRows

/-! Two deterministic resolutions of the same accepted choice. Use actual
dispatch rows and the actual early program, before execution or memory. -/
namespace NiuePay.SemanticsChoices
open InnerPaths ExecutionWrites ExecutionOperands IntegratedPolicy
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

def key : Key := 3
def alternate : Rules := rules.map fun (k,r) => (k,if k = key then 4 else r)

theorem selected : switchOn key rules = 2 ∧ switchOn key alternate = 4 := by decide

theorem others_same (k : Key) (ne : k ≠ key) :
    switchOn k alternate = switchOn k rules := by
  unfold alternate
  generalize rules = rs
  induction rs with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨a,b⟩ := p
    by_cases h : k = a
    · subst a
      simp [switchOn,ne]
    · simp [switchOn,h,ih]

theorem alternatives :
    sites.all (checked alternate) = true ∧
    (sites.filter fun s => s.key == key).length = 37 ∧
    others.all (fun k => switchOn k alternate == fallback) = true := by decide +kernel

theorem accepted_both (s : Site) (mem : s ∈ sites) :
    pick rules s.key ∈ s.source ∧ pick alternate s.key ∈ s.source :=
  ⟨(valid s mem).2.2.1,(guarded alternate sites alternatives.1 s mem).2.2.1⟩

def opcode (acquire wide : Bool) :=
  0x887f0441 + (if acquire then 0x8000 else 0) + (if wide then 0x40000000 else 0)

def name (acquire : Bool) : String :=
  if acquire then "zdecode_ldaxp_aarch64_instrs_memory_exclusive_pair"
  else "zdecode_ldxp_aarch64_instrs_memory_exclusive_pair"

def hit (acquire wide : Bool) : Dispatch.Outcome :=
  (if acquire then 579 else 580,
   .call (name acquire) [1,2,1,acquire.toNat,31,1,wide.toNat])

theorem routed (acquire wide side : Bool) :
    Dispatch.decode side "A64" (opcode acquire wide) (-1) = hit acquire wide := by
  cases side
  · cases acquire <;> cases wide <;> decide +kernel
  · rw [Dispatch.decode_eq]
    cases acquire <;> cases wide <;> decide +kernel

def path (acquire : Bool) : Code :=
  if acquire then chunk3328[31]'(by decide) else chunk3424[24]'(by decide)

def undefinedAt (acquire : Bool) : Fault :=
  .error "Undefined" "" (if acquire then "src/instrs64.sail:29048.14-29048.38"
                        else "src/instrs64.sail:29134.14-29134.38")

def taken : Fault := .error "ExceptionTaken" "" "src/builtins.sail:52.4-52.33"

variable {α : Type}

def resolve (m : Machine α) (w : Nat) (policy : Rules) : Machine α :=
  {m with
    lengths := {m.lengths with word := w}
    read := fun s k args => if k = "zUnpredictable_LDPOVERLAP" then
      (switchOn key policy).val else m.read s k args}

theorem active (m : Machine α) (s : Store α)
    (load : m.lengths.word / 4194304 % 2 = 1)
    (dest : m.lengths.word % 32 = m.lengths.word / 1024 % 32) :
    holds m s false e2676 = true := by
  simp [holds,eval,frame,binary,e2676,e2675,e2674,e2673,e2672,e2671,e2670,e2634,e2631,
        e82,e32,e23,e22,e21,e0,slice,load,dest,bit,test]

theorem checkedPaths (m : Machine α) (s : Store α) (h : holds m s false e2676 = true) :
    (m.read s "zUnpredictable_LDPOVERLAP" [] = 2 →
      holds m s false e2682 = true ∧ holds m s false e2685 = true) ∧
    (m.read s "zUnpredictable_LDPOVERLAP" [] = 4 →
      holds m s false e2682 = true ∧ holds m s false e2685 = false ∧ holds m s false e2689 = true) := by
  simp only [holds] at h ⊢
  constructor
  · intro v
    have q : eval (frame m s) false e2677 = 2 := v
    simp only [e2682,e2681,e2680,e2679,e2678,e2685,e2684,e2683]
    simp only [eval,binary,h,q,e0,e1406,e1408,e2583,Bool.false_eq_true,if_false,bit_test]
    decide
  · intro v
    have q : eval (frame m s) false e2677 = 4 := v
    simp only [e2689,e2688,e2687,e2686,e2682,e2681,e2680,e2679,e2678,e2685,e2684,e2683]
    simp only [eval,binary,h,q,e0,e1406,e1408,e2583,Bool.false_eq_true,if_false,bit_test]
    decide

theorem first (acquire : Bool) : ∃ loc tail, (path acquire).early =
    ⟨e2676,.require e2682 loc⟩ :: ⟨e2685,.raise (undefinedAt acquire)⟩ ::
    ⟨e2689,.raise taken⟩ :: tail := by
  cases acquire
  · exact ⟨"src/instrs64.sail:29128.84-29128.85", (chunk3424[24]'(by decide)).early.drop 3,rfl⟩
  · exact ⟨"src/instrs64.sail:29042.84-29042.85", (chunk3328[31]'(by decide)).early.drop 3,rfl⟩

theorem exits (m : Machine α) (s : Store α) (acquire : Bool) (w : Nat)
    (load : w / 4194304 % 2 = 1) (dest : w % 32 = w / 1024 % 32) :
    source (resolve m w rules) (path acquire).early s = .thrown s (undefinedAt acquire) ∧
    source (resolve m w alternate) (path acquire).early s = .thrown s taken := by
  have hr := active (resolve m w rules) s load dest
  have ha := active (resolve m w alternate) s load dest
  obtain ⟨r₁,r₂⟩ := (checkedPaths _ _ hr).1 rfl
  obtain ⟨a₁,a₂,a₃⟩ := (checkedPaths _ _ ha).2 rfl
  obtain ⟨loc,tail,prefixEq⟩ := first acquire
  rw [prefixEq]
  simp only [InnerPaths.source,hr,ha,sourceAction,r₁,r₂,a₁,a₂,a₃,Bool.false_eq_true,if_true,if_false,and_self]

theorem emitted (m : Machine α) (s : Store α) (acquire : Bool) (w : Nat)
    (load : w / 4194304 % 2 = 1) (dest : w % 32 = w / 1024 % 32) :
    generated (resolve m w rules) (path acquire).early ⟨s,none⟩ =
      ⟨s,some (undefinedAt acquire)⟩ ∧
    generated (resolve m w alternate) (path acquire).early ⟨s,none⟩ = ⟨s,some taken⟩ := by
  have hr := active (resolve m w rules) s load dest
  have ha := active (resolve m w alternate) s load dest
  obtain ⟨r₁,r₂⟩ := (checkedPaths _ _ hr).1 rfl
  obtain ⟨a₁,a₂,a₃⟩ := (checkedPaths _ _ ha).2 rfl
  obtain ⟨loc,tail,prefixEq⟩ := first acquire
  rw [prefixEq]
  simp only [generated,generatedAction,test_agreement,hr,ha,r₁,r₂,a₁,a₂,a₃,stop,
    Option.isSome_none,Option.isSome_some,Bool.false_eq_true,if_true,if_false,and_self]

def permitted (policy : Rules) : Prop :=
  sites.all (checked policy) = true ∧ others.all (fun k => switchOn k policy == fallback) = true

/-- Even restricting the source to globally consistent key-based replies
leaves two different early outcomes for the exact same projected input. -/
def permits (m : Machine α) (s : Store α) (acquire : Bool) (word : Nat) (f : Fault) :=
  ∃ policy, permitted policy ∧
    InnerPaths.source (resolve m word policy) (path acquire).early s = .thrown s f

theorem ambiguous (m : Machine α) (s : Store α) (acquire : Bool) (w : Nat)
    (load : w / 4194304 % 2 = 1) (dest : w % 32 = w / 1024 % 32) :
    permits m s acquire w (undefinedAt acquire) ∧ permits m s acquire w taken ∧
    undefinedAt acquire ≠ taken := by
  have h := exits m s acquire w load dest
  refine ⟨⟨rules,⟨passes,unchanged⟩,h.1⟩,
    ⟨alternate,⟨alternatives.1,alternatives.2.2⟩,h.2⟩,?_⟩
  cases acquire <;> decide

theorem all_registers (m : Machine α) (s : Store α) (acquire wide : Bool) (n t : Fin 32) :
    let w := 0x887f0000 + (if acquire then 32768 else 0) +
      (if wide then 1073741824 else 0) + t.val*1024 + n.val*32 + t.val
    permits m s acquire w (undefinedAt acquire) ∧ permits m s acquire w taken ∧
      undefinedAt acquire ≠ taken := by
  intro w
  have top : w / 4194304 = (if wide then 801 else 545) := by
    cases acquire <;> cases wide <;> simp [w] <;> omega
  have high : w / 1024 =
      (if wide then 3284928 else 2236352) + (if acquire then 32 else 0) + t.val := by
    cases acquire <;> cases wide <;> simp [w] <;> omega
  apply ambiguous
  · rw [top]
    cases wide <;> decide
  · rw [high]
    cases acquire <;> cases wide <;> simp [w,Nat.add_mod,Nat.mul_mod]

theorem no_single_result (m : Machine α) (s : Store α) (acquire wide : Bool)
    (one : Fault) :
    Dispatch.decode false "A64" (opcode acquire wide) (-1) = hit acquire wide ∧
    Dispatch.decode true "A64" (opcode acquire wide) (-1) = hit acquire wide ∧
    (let w := opcode acquire wide
     generated (resolve m w rules) (path acquire).early ⟨s,none⟩ =
       ⟨s,some (undefinedAt acquire)⟩ ∧
     permits m s acquire w (undefinedAt acquire) ∧
     ¬(∀ f, permits m s acquire w f ↔ f = one)) := by
  have load : opcode acquire wide / 4194304 % 2 = 1 := by
    cases acquire <;> cases wide <;> decide
  have dest : opcode acquire wide % 32 = opcode acquire wide / 1024 % 32 := by
    cases acquire <;> cases wide <;> decide
  obtain ⟨p,q,ne⟩ := ambiguous m s acquire _ load dest
  exact ⟨routed _ _ _,routed _ _ _,(emitted m s acquire _ load dest).1,p,
    fun unique => ne (((unique _).mp p).trans ((unique _).mp q).symm)⟩

#print axioms emitted
#print axioms ambiguous
#print axioms all_registers
#print axioms no_single_result
#print axioms selected
#print axioms others_same
#print axioms alternatives
#print axioms accepted_both
#print axioms routed
#print axioms active
#print axioms checkedPaths
#print axioms first
#print axioms exits
end NiuePay.SemanticsChoices
