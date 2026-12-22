import BranchProfile

/-! EL0 paths into the two branch-profile guards. Reads of the outer
control registers and subordinate queries are pure. Their observed
inputs are explicit here. The owner, its execution state, RME and
both effective security bits are left unrestricted. -/
namespace NiuePay.BranchProfileGuards
open BranchHelper
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 30000000

structure Owner where
  security : Fin 3
  uses32 : Bool
  rme : Bool
  high : Bool
  low : Bool

inductive Value where
  | unit | unset | bit (b : Bool) | bits (n : Nat) | security (n : Fin 3)
  | owningLevel | pair | mdcr | fcr | scr | limit | status
  deriving DecidableEq

inductive Op where
  | blocked | eq | ne | neg | concat
  | level32 | paused | haveEL | sbrbe
  | present | using32 | owner | first | second | rme | high | low | effective
  | limitEnabled | buffer | query | uninit

inductive Expr where
  | lit (v : Value)
  | get (i : Nat)
  | both (a b : Expr)
  | either (a b : Expr)
  | op (f : Op) (args : List Expr)

inductive Instr where
  | decl (i : Nat)
  | put (i : Nat) (e : Expr)
  | bindPair (i j : Nat) (e : Expr)
  | test (e : Expr) (skip : Nat)
  | jump (skip : Nat)
  | done (e : Expr)
  | stop

abbrev Code := List Instr
abbrev Env := List (Nat × Value)

structure Paths where
  allow : Code
  buffer : Code
  query : Code
  wrapper : Code

/-- PSTATE.EL is zero, HaveEL(EL3) holds and both AArch32 queries
on the current level are false. PAUSED, SBRBE and PMBLIMITR.E
read zero, and statistical profiling is implemented. A blocked
call, including a read of PMBSR.S, stops the projection. -/
def primitive (o : Owner) (inner : Option Bool) : Op → List Value → Option Value
  | .eq,[a,b] => some (.bit (decide (a = b)))
  | .ne,[a,b] => some (.bit (decide (a ≠ b)))
  | .neg,[.bit b] => some (.bit (!b))
  | .concat,[.bits hi,.bits lo] => some (.bits (2*hi + lo))
  | .level32,[.bits 0] => some (.bit false)
  | .level32,[.owningLevel] => some (.bit o.uses32)
  | .paused,[.fcr] | .sbrbe,[.mdcr] | .limitEnabled,[.limit] => some (.bits 0)
  | .haveEL,[.bits 3] => some (.bit true)
  | .present,[] | .present,[.unit] => some (.bit true)
  | .using32,[] | .using32,[.unit] => some (.bit false)
  | .owner,[] | .owner,[.unit] => some .pair
  | .first,[.pair] => some (.security o.security)
  | .second,[.pair] => some .owningLevel
  | .rme,[] | .rme,[.unit] => some (.bit o.rme)
  | .high,[.scr] => some (.bits o.high.toNat)
  | .low,[.scr] | .effective,[] | .effective,[.unit] => some (.bits o.low.toNat)
  | .uninit,[.unit] => some .unset
  | .buffer,[] | .buffer,[.unit] | .query,[.bits 0] => inner.map Value.bit
  | _,_ => none

def eval (o : Owner) (inner : Option Bool) (env : Env) : Nat → Expr → Option Value
  | 0,_ => none
  | _+1,.lit v => some v
  | _+1,.get i => env.lookup i
  | n+1,.both a b => do
    let .bit x ← eval o inner env n a | none
    if x then eval o inner env n b else some (.bit false)
  | n+1,.either a b => do
    let .bit x ← eval o inner env n a | none
    if x then some (.bit true) else eval o inner env n b
  | n+1,.op f args => do
    primitive o inner f (← args.mapM (eval o inner env n))

def run (o : Owner) (inner : Option Bool) : Nat → Code → Env → Option Bool
  | 0,_,_ | _,[],_ | _,.stop::_,_ => none
  | n+1,.decl i::tail,env => run o inner n tail ((i,.unset)::env)
  | n+1,.put i x::tail,env => do
    let v ← eval o inner env 16 x
    run o inner n tail ((i,v)::env)
  | n+1,.bindPair i j x::tail,env => do
    let .pair ← eval o inner env 16 x | none
    run o inner n tail ((i,.security o.security)::(j,.owningLevel)::env)
  | n+1,.test x k::tail,env => do
    let .bit b ← eval o inner env 16 x | none
    run o inner n (if b then tail else tail.drop k) env
  | n+1,.jump k::tail,env => run o inner n (tail.drop k) env
  | _+1,.done x::_,env => do
    let .bit b ← eval o inner env 16 x | none
    return b

def execute (pr : Code) (o : Owner) (inner : Option Bool) (env : Env) :=
  run o inner pr.length pr env

/-- Only the buffer routine queries the owner. The other routines
stop if they need a second, unmodeled decision. -/
def unused : Owner := ⟨0,false,false,false,false⟩
def allowed (g : Paths) := execute g.allow unused none [(0,.bits 0)]
def buffering (g : Paths) (o : Owner) := execute g.buffer o none [(0,.unit)]
def query (g : Paths) (v : Bool) := execute g.query unused (some v) [(0,.bits 0)]
def wrapper (g : Paths) (v : Bool) := execute g.wrapper unused (some v) [(0,.unit)]
def enabled (g : Paths) (o : Owner) := do
  let b ← buffering g o
  let e ← query g b
  wrapper g e

def Checked (g : Paths) : Prop :=
  allowed g = some false ∧ query g false = some false ∧
  (∀ b, wrapper g b = some b) ∧
  ∀ s a r h l, buffering g ⟨s,a,r,h,l⟩ = some false

instance (g : Paths) : Decidable (Checked g) := by
  unfold Checked
  infer_instance

variable {g : Paths} {p : BranchProfile.Paths}

theorem disabled (ok : Checked g) (o : Owner) : enabled g o = some false := by
  cases o
  simp [enabled,ok.2.2.2,ok.2.1,ok.2.2.1]

def record (g : Paths) (p : BranchProfile.Paths) :=
  (allowed g).bind (BranchProfile.record p)

def sample (g : Paths) (p : BranchProfile.Paths) (t b : Bool) (u v : Owner) := do
  let first ← if t && b then enabled g u else some false
  let second ← enabled g v
  BranchProfile.through p t b first second

theorem writes (ok : Checked g) (full : BranchProfile.Checked p)
    (t b : Bool) (u v : Owner) :
    record g p = some [.allowed false,.last false] ∧
    sample g p t b u v = some (.forward t :: BranchProfile.history t b) := by
  simp [record,sample,ok.1,full.1,disabled ok,
    BranchProfile.effects full t b false false (by simp [BranchProfile.Inactive])]

open BranchInterpreter (Frame)

def action (g : Paths) (p : BranchProfile.Paths) (b : Bool) (u v : Owner)
    (m : Model) (cfg : Config) (r : Request) (f : Frame) : BranchProgram.Action → Option Frame
  | .record _ => (record g p).map fun es => es.foldl BranchProfile.commit f
  | .sample _ t => (sample g p t b u v).map fun es => es.foldl BranchProfile.commit f
  | a => BranchInterpreter.applyAction m cfg r f a

theorem action_eq (ok : Checked g) (full : BranchProfile.Checked p)
    (b : Bool) (u v : Owner) (m : Model) (cfg : Config) (r : Request) :
    action g p b u v m cfg r = BranchInterpreter.applyAction m cfg r := by
  funext f a
  cases a <;> try rfl
  · rw [action,(writes ok full true b u v).1]
    rfl
  · rename_i k t
    rw [action,(writes ok full t b u v).2]
    cases t <;> cases b <;> rfl

def interpret (g : Paths) (p : BranchProfile.Paths) (b : Bool) (u v : Owner)
    (pr : BranchProgram.Programs) (m : Model) (cfg : Config)
    (s : State) (r : Request) : Option Result := do
  let trace ← BranchProgram.execute pr (BranchInterpreter.code r)
  let init := {s with kind := enter m s.kind, taken := false}
  let f ← trace.foldlM (action g p b u v m cfg r) ⟨init,none,none⟩
  let next := if f.state.taken then f.state else {f.state with pc := (f.state.pc+4)%2^64}
  return ⟨next,f.output⟩

theorem agree (ok : Checked g) (full : BranchProfile.Checked p) (b : Bool) (u v : Owner)
    {pr : BranchProgram.Programs} (covered : BranchProgram.covers pr = true)
    {m : Model} (valid : Valid m) (cfg : Config) (s : State) (r : Request)
    (known : BranchInterpreter.code r ≠ some 134) :
    interpret g p b u v pr m cfg s r = step m cfg s r := by
  rw [← BranchInterpreter.agree covered valid cfg s r known]
  unfold interpret BranchInterpreter.interpret
  rw [action_eq ok full]

/-- Source ranges are inclusive. Generated accessors mask a right shift
of the word with a right shift of UINT64_MAX. -/
structure Range where
  hi : Nat
  lo : Nat

structure Shift where
  width : Nat
  offset : Nat

def Range.read (r : Range) (x : Nat) := (x >>> r.lo) % 2^(r.hi-r.lo+1)
def Shift.read (s : Shift) (x : Nat) := ((2^64-1) >>> (64-s.width)) &&& (x >>> s.offset)
def Fits (r : Range) (s : Shift) : Prop :=
  r.lo ≤ r.hi ∧ r.hi < 64 ∧ s.width = r.hi-r.lo+1 ∧ s.offset = r.lo ∧
  ((2^64-1 : Nat) >>> (64-s.width)) = 2^s.width-1

instance (r : Range) (s : Shift) : Decidable (Fits r s) := by
  unfold Fits
  infer_instance

theorem field {r : Range} {s : Shift} (ok : Fits r s) (x : Nat) : r.read x = s.read x := by
  obtain ⟨_,_,width,offset,mask⟩ := ok
  unfold Range.read Shift.read
  rw [mask,Nat.and_comm,Nat.and_two_pow_sub_one_eq_mod,width,offset]

structure Layout (α : Type) where
  pause : α
  sbrbe : α
  limit : α
  pbt : α

def Matched (r : Layout Range) (s : Layout Shift) : Prop :=
  Fits r.pause s.pause ∧ Fits r.sbrbe s.sbrbe ∧ Fits r.limit s.limit ∧ Fits r.pbt s.pbt

instance (r : Layout Range) (s : Layout Shift) : Decidable (Matched r s) := by
  unfold Matched
  infer_instance

structure Inputs where
  el : Nat
  el3 : Bool
  level32 : Bool
  using32 : Bool
  haveSPE : Bool
  brbfcr : Nat
  mdcr : Nat
  pmblimit : Nat
  pmsidr : Nat

def observe {α : Type} (read : α → Nat → Nat) (layout : Layout α) (x : Inputs) : Option Bool := do
  guard (x.el == 0 && x.el3 && !x.level32 && !x.using32 && x.haveSPE)
  guard (read layout.pause x.brbfcr == 0 && read layout.sbrbe x.mdcr == 0 &&
    read layout.limit x.pmblimit == 0)
  return read layout.pbt x.pmsidr != 0

theorem observed {r : Layout Range} {s : Layout Shift} (ok : Matched r s) (x : Inputs) :
    observe Range.read r x = observe Shift.read s x := by
  unfold observe
  rw [field ok.1,field ok.2.1,field ok.2.2.1,field ok.2.2.2]

#print axioms field
#print axioms observed
#print axioms disabled
#print axioms writes
#print axioms action_eq
#print axioms agree
end NiuePay.BranchProfileGuards
