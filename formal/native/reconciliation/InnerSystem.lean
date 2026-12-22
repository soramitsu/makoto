import InnerRequests

/-! Project the system access checks, with architectural exception
entry and transactional rollback left to the consumer of a request. -/
namespace NiuePay.InnerSystem
open ExecutionOperands InnerRequests
set_option autoImplicit false

structure State where
  pc : BitVec 64
  instr : BitVec 32
  el : Fin 4
  present : Nat → Bool
  a32 : Bool
  bti : Bool
  guarded : Bool
  branchType : BitVec 2
  compatible : Bool
  halted : Bool
  next : BitVec 2
  tme : Bool
  depth : Int
  el2 : Bool
  tge : Bool
  e2h : Bool

inductive Reply where
  | yes | no | el0 | el1 | el2 | el3 | implementation
  deriving DecidableEq

def permit (s : State) : Reply → Bool
  | .yes => true
  | .no => false
  | .el0 => s.el.val == 0
  | .el1 => s.el.val == 1 || (s.el.val == 2 && s.e2h)
  | .el2 => s.el.val == 2 && !s.e2h
  | .el3 => s.el.val == 3
  | .implementation => false

structure Rule where
  tests : List (Field × Nat)
  reply : Reply

def part (c : Bool) (word : Nat) (f : Field) :=
  if c then selected f word else (slice f word).toNat

theorem fields (word : Nat) : part true word = part false word := by
  funext f; exact selected_eq f word

def accepts (word : Nat) (c : Bool) (r : Rule) :=
  r.tests.all fun (f,n) => part c word f == n

def scan (word : Nat) : List Rule → Reply
  | [] => .no
  | r::rs => if accepts word true r then r.reply else scan word rs

def matchesSail (word : Nat) (rs : List Rule) : Reply :=
  ((rs.find? (accepts word false)).map Rule.reply).getD .no

theorem first (word : Nat) (rs : List Rule) : scan word rs = matchesSail word rs := by
  have eq : accepts word true = accepts word false := by
    funext r; simp [accepts,fields]
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    cases h : accepts word false r <;> simp [scan,matchesSail,List.find?,eq,h,ih]

/-- Operand Rt is not part of this permission key. -/
def key (c : Bool) (op0 op1 crn crm op2 rd : Int) : Nat :=
  let a := ExecutionWrites.Expr.join 2 (.num rd) (.num op0)
  let b := ExecutionWrites.Expr.join 3 a (.num op1)
  let d := ExecutionWrites.Expr.join 4 b (.num crn)
  let e := ExecutionWrites.Expr.join 4 d (.num crm)
  (ExecutionWrites.eval ⟨0,false,fun _ _ => 0⟩ c (.join 3 e (.num op2))).toNat

theorem key_eq (a b d e f g : Int) : key true a b d e f g = key false a b d e f g := by
  simp [key,ExecutionWrites.expression]

def systemISS (c : Bool) (word : Nat) :=
  let atBits := part c word
  atBits ⟨19,2,by decide,by decide⟩ * 2^20 +
  atBits ⟨5,3,by decide,by decide⟩ * 2^17 +
  atBits ⟨16,3,by decide,by decide⟩ * 2^14 +
  atBits ⟨12,4,by decide,by decide⟩ * 2^10 +
  atBits ⟨0,5,by decide,by decide⟩ * 2^5 +
  atBits ⟨8,4,by decide,by decide⟩ * 2 +
  atBits ⟨21,1,by decide,by decide⟩

theorem syndrome (word : Nat) : systemISS true word = systemISS false word := by
  simp [systemISS,fields]

def preserve (c : Bool) (word : Nat) :=
  let bits := part c word
  let branch := bits ⟨25,7,by decide,by decide⟩ == 107 &&
    bits ⟨16,5,by decide,by decide⟩ == 31 && bits ⟨21,4,by decide,by decide⟩ != 5
  let hint := bits ⟨22,10,by decide,by decide⟩ == 852 &&
    bits ⟨12,10,by decide,by decide⟩ == 50 && bits ⟨0,5,by decide,by decide⟩ == 31 &&
    bits ⟨8,4,by decide,by decide⟩ == 4 && bits ⟨5,1,by decide,by decide⟩ == 0
  branch || hint

theorem kept (word : Nat) : preserve true word = preserve false word := by
  simp [preserve,fields]

inductive Kind where | branchTarget | systemRegister
  deriving DecidableEq

inductive Transfer where
  | normal (next : BitVec 2)
  | assertion (next : BitVec 2) (span : String)
  | take (k : Kind) (level : Nat) (pc : BitVec 64) (syndrome offset : Nat)
  | failTransaction (next : BitVec 2)
  deriving DecidableEq

def level (s : State) :=
  if s.el.val > 1 then s.el.val
  else if s.el.val == 0 && s.el2 && s.tge then 2 else 1

def checked (rs : List Rule) (s : State) (c : Bool) (op0 op1 crn crm op2 rd : Int) :
    Transfer :=
  if s.bti && s.a32 then .assertion s.next "src/v8_base.sail:10588.50-10588.51"
  else if s.bti && s.guarded && s.branchType != 0 && !s.compatible && !s.halted then
    .take .branchTarget (level s) s.pc s.branchType.toNat 0
  else
    let next := if s.bti && !preserve c s.instr.toNat then 0 else s.next
    let k := key c op0 op1 crn crm op2 rd
    let result := if c then scan k rs else matchesSail k rs
    if s.tme && s.depth > 0 then
      if result = .implementation then .assertion next "src/impdefs.sail:694.20-694.21"
      else if permit s result then .normal next else .failTransaction next
    else .normal next

def trap (s : State) (c : Bool) (target : Nat) : Transfer :=
  if s.present target && target != 0 && target >= s.el.val then
    .take .systemRegister target s.pc (systemISS c s.instr.toNat) 0
  else .assertion s.next "src/v8_base.sail:33914.86-33914.87"

def transfer (rs : List Rule) (s : State) (c : Bool) (r : Request) : Option Transfer :=
  match r.name, r.arguments with
  | "AArch64_CheckSystemAccess",[a,b,d,e,f,_,g] => some (checked rs s c a b d e f g)
  | "AArch64_SystemAccessTrap",[target,24] => some (trap s c target.toNat)
  | _,_ => none

theorem checked_eq (rs : List Rule) (s : State) (a b d e f g : Int) :
    checked rs s true a b d e f g = checked rs s false a b d e f g := by
  simp [checked,key_eq,first,kept]

theorem trap_eq (s : State) (i : Nat) : trap s true i = trap s false i := by
  simp [trap,syndrome]

theorem stop (s : State) (i : Nat) (next : BitVec 2) : trap s true i ≠ .normal next := by
  unfold trap; split <;> simp

theorem paired (rs : List Rule) (s : State) (r : Request) :
    transfer rs s true r = transfer rs s false r := by
  simp only [transfer,checked_eq,trap_eq]

#print axioms fields
#print axioms first
#print axioms key_eq
#print axioms syndrome
#print axioms kept
#print axioms checked_eq
#print axioms trap_eq
#print axioms stop
#print axioms paired
end NiuePay.InnerSystem
