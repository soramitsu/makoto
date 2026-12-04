open Norito.Native.Flow

-- Values stand for the incoming descriptors and Writer fields at their ABI offsets.
-- Distinct tokens for FP, LR and the callee's return let us check their restoration.
inductive Value
  | writer | output | schema | outSlot | schemaSlot | alignment | cursor
  | openCount (noField : Bool) | word (n : Nat)
  | parentFP | parentLR | localFP | resume | resultTag | resultSize | unknown
  deriving DecidableEq, Inhabited
open Value

structure Args where
  layout : Fin 3
  failed : Bool
  marked : Bool
  noField : Bool
  deriving DecidableEq

structure State where
  x0 : Value := writer
  x1 : Value := output
  x2 : Value := schema
  x3 : Value := unknown
  x4 : Value := unknown
  x8 : Value := unknown
  fp : Value := parentFP
  lr : Value := parentLR
  q0 : Value := unknown
  q1 : Value := unknown
  allocated : Bool := false
  saved : Bool := false
  stored : Bool := false
  equal : Bool := false
  call : Option Nat := none
  deriving Inhabited

inductive Exit
  | refused | forwarded (layout : Nat)
  deriving DecidableEq

def execute (code : Array Nat) (a : Args) : Nat → Nat → State → Option Exit
  | 0, _, _ => none
  | fuel+1, pc, s => do
    guard (base ≤ pc && (pc-base)%4 == 0)
    let w ← code[(pc-base)/4]?
    let next := execute code a fuel (pc+4)
    let jump (take : Bool) : Option Exit := do
      let q ← target pc (bits w 5 19) 19
      execute code a fuel (if take then q else pc+4) s
    match w with
    | 0xd100c3ff => guard (!s.allocated); next {s with allocated := true}
    | 0xa9027bfd =>
      guard (s.allocated && s.fp == parentFP && s.lr == parentLR)
      next {s with saved := true}
    | 0x910083fd => guard s.allocated; next {s with fp := localFP}
    | 0x3dc00021 => guard (s.x1 == output); next {s with q1 := output}
    | 0x3dc00040 => guard (s.x2 == schema); next {s with q0 := schema}
    | 0xad0007e0 =>
      guard (s.allocated && s.q0 == schema && s.q1 == output)
      next {s with stored := true}
    | 0x39406008 => guard (s.x0 == writer); next {s with x8 := word a.failed.toNat}
    | 0xf9401008 => guard (s.x0 == writer); next {s with x8 := openCount a.noField}
    | 0xb100051f =>
      let openCount noField := s.x8 | none
      next {s with equal := noField}
    | 0xb9400002 => guard (s.x0 == writer); next {s with x2 := word a.layout.val}
    | 0x7100045f =>
      let word n := s.x2 | none
      next {s with equal := n == 1}
    | 0x39406408 => guard (s.x0 == writer); next {s with x8 := word a.marked.toNat}
    | 0xd2800002 => next {s with x2 := word 0}
    | 0xa9409003 => guard (s.x0 == writer); next {s with x3 := alignment, x4 := cursor}
    | 0x910043e0 => guard s.allocated; next {s with x0 := outSlot}
    | 0x910003e1 => guard s.allocated; next {s with x1 := schemaSlot}
    | 0xd2800001 => next {s with x1 := word 0}
    | 0xd2800000 => next {s with x0 := word 0}
    | 0xa9427bfd =>
      guard (s.allocated && s.saved)
      next {s with fp := parentFP, lr := parentLR, saved := false}
    | 0x9100c3ff =>
      guard (s.allocated && !s.saved)
      next {s with allocated := false}
    | 0xd65f03c0 =>
      guard (!s.allocated && s.fp == parentFP && s.lr == parentLR)
      match s.call with
      | none => guard (s.x0 == word 0 && s.x1 == word 0); return .refused
      | some n => guard (s.x0 == resultTag && s.x1 == resultSize); return .forwarded n
    | _ =>
      if w >>> 26 == 37 then
        guard ((← target pc (bits w 0 26) 26) == SealFrame.start)
        guard (s.allocated && s.saved && s.stored && s.call.isNone && s.x0 == outSlot &&
               s.x1 == schemaSlot && s.x3 == alignment && s.x4 == cursor)
        let word n := s.x2 | none
        next {s with call := some n, lr := resume, x0 := resultTag, x1 := resultSize,
                      x2 := unknown, x3 := unknown, x4 := unknown, x8 := unknown,
                      q0 := unknown, q1 := unknown}
      else if w >>> 26 == 5 then
        execute code a fuel (← target pc (bits w 0 26) 26) s
      else if w &&& 0xff00001f == 0x35000008 then
        let word n := s.x8 | none
        jump (n % 2^32 != 0)
      else if w &&& 0xff00001f == 0x54000000 then jump s.equal
      else if w &&& 0xff00001f == 0x54000001 then jump (!s.equal)
      else none

def effective (l : Fin 3) (marked : Bool) : Fin 3 :=
  if l.val = 1 ∧ !marked then 0 else l

theorem shape : ∀ (l : Fin 3) (f m z : Bool),
    execute raw ⟨l,f,m,z⟩ 30 base {} =
      some (if f || !z then .refused else .forwarded (effective l m).val) := by decide +kernel

structure Loans where
  out : BitVec 64
  schema : BitVec 64
  cap : BitVec 64
  schemaLen : BitVec 64
  stack : BitVec 64
  pos : BitVec 64
  alignment : BitVec 64
  checksum : BitVec 64
  headerStack : BitVec 64
  headerSchemaStack : BitVec 64
  schemaBytes : BitVec 128

def valid (b : Loans) (l : Fin 3) :=
  SealPaths.valid b.out b.schema 0 (b.stack+16) b.stack 0 b.cap b.schemaLen 0 b.pos
    b.alignment (.ofNat 64 l.val) b.checksum

def calleeDone (b : Loans) (l : Fin 3) :=
  SealFrame.Done b.out b.schema 0 (b.stack+16) b.stack 0 b.cap b.schemaLen 0 b.pos
    b.alignment (.ofNat 64 l.val) b.checksum b.headerStack b.headerSchemaStack b.schemaBytes

theorem validFor (b : Loans) (l : Fin 3) (h : valid b 0 = true) : valid b l = true := by
  have tags : l = 0 ∨ l = 1 ∨ l = 2 := by omega
  rcases tags with rfl | rfl | rfl <;> exact h

theorem nativeReturns (b : Loans) (a : Args) (loans : valid b 0 = true) :
    (execute raw a 30 base {} = some .refused) ∨
    (execute raw a 30 base {} = some (.forwarded (effective a.layout a.marked).val) ∧
     calleeDone b (effective a.layout a.marked)) := by
  rcases a with ⟨l,f,m,z⟩
  rw [shape]
  by_cases reject : (f || !z) = true
  · exact Or.inl (by simp [reject])
  · right
    exact ⟨by simp [reject], SealFrame.nativeReturns _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (validFor b _ loans)⟩

-- Replaying the real call prefix on the BL-to-self-branch mutant exhausts the instruction budget.
theorem stuckCall : execute (raw.set! callIndex 0x14000000) ⟨0,false,false,true⟩ 30 base {} = none := by decide +kernel
