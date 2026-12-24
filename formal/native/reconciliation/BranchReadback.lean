import BranchWrites

/-! Recognize complete token sequences for Hint_Branch and the reset
conditional. Only compiler-generated names and the two write choices
vary. Extraction of the token spans from the translation unit and
resolution of the enclosing exception label remain external. -/
namespace NiuePay.BranchReadback
open BranchHelper BranchWrites
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000

structure Tokens where
  hint : List String
  reset : List String
  deriving DecidableEq

def sail (p : Code) : Tokens :=
  ⟨["function","Hint_Branch","hint","=","{"] ++
    (if p.hint then ["Branchtypetaken","=","hint",";"] else []) ++ ["return","(",")","}"],
   ["if","Branchtypetaken","==","BranchType_RESET","then","{","CheckResetCatch","(",")",";",
    if p.reset = .global then "Branchtypetaken" else "BranchTaken",
    "=","BranchType_UNKNOWN","}",";","__InstructionExecute","(",")"]⟩

structure Labels where
  cleanup : Nat
  dead : Nat
  finish : Nat
  handler : Nat
  unitVal : Nat
  test : Nat
  joinVar : Nat
  catchVar : Nat
  escape : Nat
  assignment : Nat

def generated (p : Code) (n : Labels) : Tokens :=
  let done := "cleanup_" ++ toString n.cleanup
  let dead := "end_cleanup_" ++ toString n.dead
  let ret := "end_function_" ++ toString n.finish
  let exc := "end_block_exception_" ++ toString n.handler
  let val := "zcbz3" ++ toString n.unitVal
  let assigned := "zgsz3" ++ toString n.assignment
  let test := "zgaz3" ++ toString n.test
  let joinVar := "zgsz3" ++ toString n.joinVar
  let catchVar := "zgsz3" ++ toString n.catchVar
  let escape := "end_block_exception_" ++ toString n.escape
  let target := if p.reset = .global then "zBranchtypetaken" else "zBranchTaken"
  ⟨["unit","zHint_Branch","(","enum","zBranchType","zhint",")","{","__label__",
     done,",",dead,",",ret,",",exc,";","unit",val,";"] ++
    (if p.hint then ["{","zBranchtypetaken","=","zhint",";","unit",assigned,";",
      assigned,"=","UNIT",";","}"] else []) ++
    [val,"=","UNIT",";","goto",done,";","goto",dead,";",done,":",";","goto",ret,";",dead,":",";",ret,":",";",
     "return",val,";",exc,":",";","return","UNIT",";","}"],
   ["bool",test,";",test,"=","eq_zBranchType","(","zBranchtypetaken",",","zBranchType_RESET",")",";",
    "unit",joinVar,";","if","(",test,")","{","{","unit",catchVar,";","{",
    catchVar,"=","zCheckResetCatch","(","UNIT",")",";","if","(","have_exception",")","{",
    "goto",escape,";","}","}","}",target,"=","zBranchType_UNKNOWN",";",
    joinVar,"=","UNIT",";","}","else","{",joinVar,"=","UNIT",";","}"]⟩

/-- The input projection must reproduce both sets of observed tokens.
Two probes distinguish all four write configurations. -/
def accepts (src tgt : Tokens) (n : Labels) (a b : Code) : Bool :=
  decide (src = sail a) && decide (tgt = generated b n) && n.joinVar != n.catchVar &&
  decide ((source a ⟨.direct,.unknown⟩ false (some .call)).value.reg =
          (compiled b ⟨.direct,.unknown⟩ false (some .call)).value.reg) &&
  decide ((source a ⟨.reset,.direct⟩ false none).value.reg =
          (compiled b ⟨.reset,.direct⟩ false none).value.reg)

variable {l r : Tokens} {n : Labels} {a b : Code}

theorem decodes (ok : accepts l r n a b = true) :
    l = sail a ∧ r = generated b n ∧ n.joinVar ≠ n.catchVar ∧ a = b := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at ok
  exact ⟨ok.1.1.1.1,ok.1.1.1.2,ok.1.1.2,distinguish ok.1.2 ok.2⟩

theorem correspondence (ok : accepts l r n a b = true)
    (s : Store) (caught : Bool) (arg : Option Kind) :
    source a s caught arg = compiled b s caught arg := by
  rw [(decodes ok).2.2.2]
  exact agree _ _ _ _

theorem matched (ok : accepts l r n a b = true)
    (hint : a.hint = true) (write : a.reset = .global)
    (rows other : List Route) (valid : Valid (a.toModel rows)) (routes : rows = other) :
    BranchTransfer.Matches (a.toModel rows) (b.toModel other) := by
  refine ⟨valid,hint,decide_eq_true write,?_⟩
  rw [(decodes ok).2.2.2,routes]

theorem cannot_mix (diff : a ≠ b) : accepts l r n a b = false := by
  exact Bool.eq_false_iff.mpr (fun ok => diff (decodes ok).2.2.2)

#print axioms decodes
#print axioms correspondence
#print axioms matched
#print axioms cannot_mix
end NiuePay.BranchReadback
