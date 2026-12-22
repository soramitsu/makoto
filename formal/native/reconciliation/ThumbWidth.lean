import Init

/-! Width formulas and the finite observer for the RAM-only reset trials.
Values in a pair are the T16 case and the case for the other encodings.
The observer is restricted to the listed instruction images and reset state. -/
namespace NiuePay.Thumb
set_option autoImplicit false

abbrev Choice := Nat × Nat

structure Widths where
  seq : Choice
  ret : Choice
  il64 : Choice
  il32 : Choice
  deriving DecidableEq

def select (enc : Nat) (options : Choice) := if enc = 2 then options.1 else options.2
def lengthBits (enc : Nat) := if enc = 2 then 16 else 32
def bytes (enc : Nat) := lengthBits enc / 8
def il (enc : Nat) (valid : Bool) := if valid then if lengthBits enc = 32 then 1 else 0 else 1
def reported (enc : Nat) (p : Choice) (valid : Bool) := if valid then select enc p else 1

def Matches (w : Widths) : Prop :=
  ∀ enc pc n (valid : Bool),
    (pc + select enc w.seq) % 2^64 = (pc + bytes enc) % 2^64 ∧
    ((pc + select enc w.ret) % 2^64) % 2^n = ((pc + bytes enc) % 2^64) % 2^n ∧
    reported enc w.il64 valid = il enc valid ∧ reported enc w.il32 valid = il enc valid

def desired : Widths := ⟨(2,4),(2,4),(0,1),(0,1)⟩

theorem dynamic_width : Matches desired := by
  intro enc pc n valid
  by_cases h : enc = 2 <;> cases valid <;>
    simp [desired, select, bytes, lengthBits, reported, il, h]

theorem through_other (w : Widths)
    (ok : w.seq.2 = 4 ∧ w.ret.2 = 4 ∧ w.il64.2 = 1 ∧ w.il32.2 = 1)
    (enc : Nat) (other : enc ≠ 2) (valid : Bool) :
    select enc w.seq = bytes enc ∧ select enc w.ret = bytes enc ∧
    reported enc w.il64 valid = il enc valid ∧ reported enc w.il32 valid = il enc valid := by
  obtain ⟨s,r,a,b⟩ := ok
  cases valid <;> simp [select, reported, il, lengthBits, bytes, other, s,r,a,b]

/-- The retired fields that vary in these trials. The remaining fields
are constrained by the full serialization in row. -/
structure Sample where
  pc : Nat := 0
  r0 : Nat := 0
  enc : Nat := 0
  opcode : Nat := 0
  taken : Nat := 1
  branch : Nat := 2
  elr1 : Nat := 0
  esr1 : Nat := 0
  el : Nat := 0
  see : Nat := 0

def saved (thumb : Bool) : Nat := if thumb then 0x1f0 else 0x1d0

/-- All 55 observed integers including the complete ProcState. -/
def row (thumb : Bool) (s : Sample) (stage : Nat := 11) : List Nat :=
  let interrupted := if s.esr1 = 0 then 0 else 1
  let user := if s.el = 0 then 1 else 0
  let x1 := if stage = 0 then 0 else if stage < 4 then 0x501 else
      if stage < 7 then 2^31 else if stage < 9 then saved thumb else 4096
  [s.pc,s.r0,x1,s.enc,s.opcode,(if stage = 0 then 0 else 14),s.taken,s.branch,0,
   s.elr1,(if stage < 10 then 0 else 4096),interrupted * saved thumb,
   (if stage < 8 then 0 else saved thumb),s.esr1,0,0,0,0,0,
   (if stage < 2 then 48 else 0x501),(if stage < 5 then 0 else 2^31),0x400800,0,
   1,interrupted,0,1,0,0,s.el,0,1,0,1,0,0,0,(if stage < 11 then 0 else 16),
   0,(if s.el = 1 then 1 else 0),0,0,0,0,(if user = 1 then 0 else 1),
   0,0,user * thumb.toNat,interrupted,0,0,0,0,user,s.see]

def boot (thumb : Bool) : List (List Nat) :=
  let words : List (Nat × Nat) := [(0,0),(0xd280a021,698),(0xd51e1101,702),(0xd5033fdf,483),
    (0xd2b00001,698),(0xd51c1101,702),(0xd5033fdf,483),
    ((if thumb then 0xd2803e01 else 0xd2803a01),698),(0xd51e4001,702),
    (0xd2820001,698),(0xd51e4021,702)]
  (List.range 11).map (fun i =>
    let op := words[i]?.getD (0,0)
    row thumb {pc:=4*i, opcode:=op.1, see:=op.2, el:=3, taken:=if i=0 then 1 else 0,
               branch:=if i=0 then 9 else 10} i) ++
    [row thumb {pc:=4096, opcode:=0xd69f03e0, see:=203}]

def memory (a b pc : Nat) : Nat :=
  ([a,b,0x2022,0x2033,0x2044,0x2055,0x2066][(pc-4096)/2]?).getD 0

def takeTrap (w : Widths) (s : Sample) (tag ec iss : Nat) (valid resumeNext : Bool) : Sample :=
  let ilBit := reported s.enc w.il64 valid
  let syndrome := ec * 2^26 + ilBit * 2^25 + iss
  {s with pc:=0x600, el:=1, taken:=1, branch:=7, see:=tag, esr1:=syndrome,
          elr1:=if resumeNext then s.pc + select s.enc w.ret else s.pc}

/-- Predict the recorded cases. BEQ and BNE here follow the pinned model's
default condition outside IT. This is an observation of that implementation. -/
def one (w : Widths) (thumb : Bool) (a b : Nat) (prev : Sample) : Sample :=
  if prev.el = 1 then
    {prev with pc:=prev.elr1, taken:=1, branch:=2, el:=0, see:=203, enc:=0, opcode:=0xd69f03e0}
  else
    let hw := memory a b prev.pc
    let next := memory a b (prev.pc+2)
    let enc := if !thumb then 1 else if hw / 2048 < 29 then 2 else 3
    let opcode := if enc = 2 then hw else if enc = 1 then next * 65536 + hw else hw * 65536 + next
    let s := {prev with enc,opcode,taken:=0}
    let fall := {s with pc:=s.pc + select enc w.seq}
    if enc = 1 ∧ opcode = 0xe3a00007 then {fall with r0:=7,see:=3009}
    else if enc = 1 ∧ opcode = 0xef000001 then takeTrap w s 3251 0x11 1 true true
    else if enc = 3 ∧ opcode = 0xf3af8000 then {fall with see:=3038}
    else if enc = 2 ∧ hw / 256 = 0x20 then {fall with r0:=hw%256,see:=3011}
    else if hw = 0xbf00 then {fall with see:=3037}
    else if hw = 0xdf01 then takeTrap w s 3252 0x11 1 true true
    else if hw = 0xde00 then takeTrap w s 3288 0 0 false false
    else if hw = 0xbe01 then takeTrap w s 2867 0x38 1 true false
    else if hw = 0xb908 then {fall with see:=2878}
    else if hw = 0xb108 then {s with pc:=s.pc+6,taken:=1,branch:=5,see:=2878}
    else if hw = 0xd001 ∨ hw = 0xd101 then {s with pc:=s.pc+6,taken:=1,branch:=5,see:=2852}
    else if hw = 0xe001 then {s with pc:=s.pc+6,taken:=1,branch:=5,see:=2853}
    else if hw = 0xe7fe then {s with taken:=1,branch:=5,see:=2853}
    else {pc:=0,el:=3,see:=999999}

def steps (w : Widths) (thumb : Bool) (a b : Nat) : Nat → Sample → List (List Nat)
  | 0,_ => []
  | n+1,s =>
    let u := one w thumb a b s
    row thumb u :: steps w thumb a b n u

def run (w : Widths) (thumb : Bool) (a b n : Nat) : List (List Nat) :=
  boot thumb ++ steps w thumb a b n {pc:=4096, opcode:=0xd69f03e0, see:=203}

theorem mov_next (w : Widths) :
    (one w true 0x2007 0x2011 {pc:=4096}).pc = 4096 + w.seq.1 ∧
    (one w true 0x2007 0x2011 {pc:=4096}).r0 = 7 := ⟨rfl,rfl⟩

theorem return_target (w : Widths) :
    (one w true 0xdf01 0x2011 {pc:=4096}).elr1 = 4096 + w.ret.1 := rfl

end NiuePay.Thumb

