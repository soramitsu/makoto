import Std

/-! Core syntax in serde declaration order. References are indices into
    the corresponding tables. Schema.lean checks their wire widths and
    reconstructs the sorted JSON fields. Boxed recursion is structural
    here. The declarations do not by themselves certify Core typing. -/
namespace Makoto.S1.Schema

structure Span where
  file : Nat
  lo : Nat
  hi : Nat

structure QName where
  modName : String
  name : String

inductive TypeOrigin where
  | Tuple | Closure | FnType | Instance
  deriving DecidableEq

inductive LocalOrigin where
  | Source (name : String) (shadow : Nat)
  | Temp (x0 : Nat)

inductive ClauseOrigin where
  | SpecFile | Inline | Refinement | Intrinsic
  deriving DecidableEq

inductive ParamMode where
  | Value | Ref | RefMut | Ghost
  deriving DecidableEq

inductive Effect where
  | Io | Alloc | Fs | Net | Time | Rand | Env | Thread
  deriving DecidableEq

inductive IntTy where
  | U8 | U16 | U32 | U64 | Usize | I8 | I16 | I32 | I64 | U128 | I128
  deriving DecidableEq

inductive SpecBinOp where
  | Add | Sub | Mul | Div | Mod | Eq | Ne | Lt | Le | Gt | Ge | And | Or | Implies | Iff
  deriving DecidableEq

inductive MachineOp where
  | Cast | CastWrap | BitAnd | BitOr | BitXor | BitNot | Shl | ShlWrap | Shr | AddWrap
  | SubWrap | MulWrap
  deriving DecidableEq

inductive UnOp where
  | Neg | Not | BitNot
  deriving DecidableEq

inductive BinOp where
  | Add | Sub | Mul | AddWrap | SubWrap | MulWrap | Div | Rem | Shl | ShlWrap | Shr | BitAnd
  | BitOr | BitXor | Eq | Ne | Lt | Le | Gt | Ge
  deriving DecidableEq

inductive HeapOp where
  | VecNew | VecTryReserve | VecPush | VecPop | VecInsert | VecRemove | VecSwapRemove
  | VecTruncate | VecExtendFromSlice | VecReverse | VecCapacity | SliceSwap | BoxTryNew
  | SharedTryNew | SharedClone | MemReplace | MemSwap | VecEnvCopy | EnvLookup
  deriving DecidableEq

inductive SyncOp where
  | TaskJoin | TaskDetach | TaskCancel | TaskYield | TaskPark | TaskUnpark | TaskCurrent
  | TaskId | RuntimeWorkers | MutexNew | MutexIntoInner | AtomicNew | AtomicLoad
  | AtomicStore | AtomicSwap | AtomicCompareExchange | AtomicFetchAddWrap | AtomicIntoInner
  deriving DecidableEq

inductive HostOp where
  | Arg | Open | Read | ReadAt | Write | Sync | Close | Temporary | Mkdir | Link | Unlink
  | DirNext | Sleep | SteadyMs | UnixSeconds | Wipe | Random | Connect | TlsVerified
  | TlsConnect | TlsPeerDer | X25519Public | X25519Shared | MlKem768Public | MlKem768Decap
  | MlDsa65Verify | ChachaSeal | ChachaOpen | Argon2id | BlsSign | FileSnapshot | EnvGet
  | UnixMs | SleepUntil | Listen | LocalPort | Accept | Recv | Send | Shutdown | NetClose
  | TlsClient | TlsAlpn | TlsServer
  | HardenProcess | FileStat | TlsServerNoClientAuth | TcpNodelay | UnixConnect | PathStat
  | SignalWait | SteadyNs
  deriving DecidableEq

inductive Intrinsic where
  | PrintInt
  | PrintUint
  | PrintBool
  | PrintStr
  | Println
  | ReadByte
  | PrintBytes
  | EprintBytes
  | Host (x0 : HostOp)
  | Heap (x0 : HeapOp)
  | Sync (x0 : SyncOp)

inductive Ty where
  | Unit
  | Bool
  | Int (x0 : IntTy)
  | Array (x0 : Ty) (x1 : Nat)
  | Slice (x0 : Ty)
  | Option (x0 : Ty)
  | Struct (x0 : Nat)
  | Enum (x0 : Nat)
  | Refined (x0 : Nat)
  | MathInt
  | MathNat
  | Seq (x0 : Ty)
  | Box (x0 : Ty)
  | Vec (x0 : Ty)
  | Shared (x0 : Ty)
  | Mutex (x0 : Ty)
  | Atomic (x0 : Ty)
  | Task (x0 : Ty)
  | MathMap (x0 : Ty) (x1 : Ty)
  | MathSet (x0 : Ty)

structure FieldDef where
  name : String
  ty : Ty

structure StructDef where
  name : QName
  fields : List FieldDef
  copy : Bool
  linear : Bool
  origin : Option TypeOrigin
  span : Span

structure EnumDef where
  name : QName
  variants : List String
  payloads : List (List Ty)
  origin : Option TypeOrigin
  span : Span

structure LocalDecl where
  origin : LocalOrigin
  ty : Ty
  ghost : Bool
  isMutable : Bool
  span : Span

structure Param where
  localId : Nat
  mode : ParamMode

mutual
  structure Spec where
    kind : SpecKind
    ty : Ty
    span : Span

  inductive SpecKind where
    | Local (x0 : Nat)
    | Bound (x0 : Nat)
    | SelfValue
    | Result
    | Old (x0 : Spec)
    | Int (x0 : String)
    | Bool (x0 : Bool)
    | Unit
    | IntMin (x0 : IntTy)
    | IntMax (x0 : IntTy)
    | Lift (x0 : Spec)
    | Coerce (x0 : Spec)
    | Not (x0 : Spec)
    | Neg (x0 : Spec)
    | Binary (x0 : SpecBinOp) (x1 : Spec) (x2 : Spec)
    | Machine (x0 : MachineOp) (x1 : IntTy) (x2 : List Spec)
    | Field (x0 : Spec) (x1 : Nat)
    | View (x0 : Spec)
    | SeqLen (x0 : Spec)
    | SeqIndex (x0 : Spec) (x1 : Spec)
    | SeqUpdate (x0 : Spec) (x1 : Spec) (x2 : Spec)
    | SeqSubrange (x0 : Spec) (x1 : Spec) (x2 : Spec)
    | SeqPush (x0 : Spec) (x1 : Spec)
    | SeqConcat (x0 : Spec) (x1 : Spec)
    | SeqEmpty
    | SeqLit (x0 : List Spec)
    | Call (x0 : Nat) (x1 : List Spec)
    | If (x0 : Spec) (x1 : Spec) (x2 : Spec)
    | Match (x0 : Spec) (x1 : List SpecArm)
    | Let (x0 : Binder) (x1 : Spec) (x2 : Spec)
    | Forall (x0 : List Binder) (x1 : Spec)
    | Exists (x0 : List Binder) (x1 : Spec)
    | Struct (x0 : Nat) (x1 : List Spec)
    | Array (x0 : List Spec)
    | Repeat (x0 : Spec) (x1 : Nat)
    | Some (x0 : Spec)
    | None
    | Variant (x0 : Nat) (x1 : Nat) (x2 : List Spec)
    | MapEmpty
    | MapInsert (x0 : Spec) (x1 : Spec) (x2 : Spec)
    | MapRemove (x0 : Spec) (x1 : Spec)
    | MapGet (x0 : Spec) (x1 : Spec)
    | MapDom (x0 : Spec)
    | SetEmpty
    | SetInsert (x0 : Spec) (x1 : Spec)
    | SetRemove (x0 : Spec) (x1 : Spec)
    | SetContains (x0 : Spec) (x1 : Spec)
    | SetLen (x0 : Spec)
    | Tag (x0 : Spec)
    | Capacity (x0 : Spec)

  structure Binder where
    id : Nat
    name : String
    ty : Ty
    range : Option (Spec × Spec)

  structure SpecArm where
    pattern : SpecPattern
    body : Spec

  inductive SpecPattern where
    | Some (x0 : Option Binder)
    | None
    | Variant (x0 : Nat)
    | Int (x0 : String)
    | Bool (x0 : Bool)
    | Wildcard
    | Bind (variant : Nat) (binders : List (Option Binder))
end

structure RefineDef where
  name : QName
  base : Ty
  pred : Spec
  span : Span

inductive TypeDef where
  | Struct (x0 : StructDef)
  | Enum (x0 : EnumDef)
  | Refine (x0 : RefineDef)

structure ConstDef where
  name : QName
  ty : Ty
  value : Spec
  isPublic : Bool
  span : Span

structure Clause where
  prop : Spec
  origin : ClauseOrigin
  span : Span

structure SpecFn where
  name : QName
  params : List Nat
  locals : List LocalDecl
  ret : Ty
  requires : List Clause
  decreases : List Spec
  body : Spec
  recursive : Bool
  isSealed : Bool
  isPublic : Bool
  span : Span

structure TraitContract where
  requires : List Clause
  ensures : List Clause

structure ExampleArg where
  before : Spec
  after : Option Spec

structure Example where
  name : QName
  callee : Nat
  args : List ExampleArg
  outcome : Option Spec
  positive : Bool
  span : Span

inductive Hint where
  | Auto
  | Arith
  | Bits
  | Compute
  | Unfold (x0 : List Nat)

mutual
  structure GhostStmt where
    kind : GhostKind
    site : Nat
    span : Span

  inductive GhostKind where
    | Assert (prop : Spec) (hint : Hint)
    | AssertBy (prop : Spec) (steps : List GhostStmt)
    | AssertForall (binders : List Binder) (guard : Option Spec) (prop : Spec)
        (steps : List GhostStmt)
    | Assume (prop : Spec)
    | Let (dst : Nat) (value : Spec)
    | LemmaCall (lemma : Nat) (args : List Spec)
    | If (cond : Spec) (thenSteps : List GhostStmt) (elseSteps : List GhostStmt)
    | Match (scrutinee : Spec) (arms : List GhostArm)

  structure GhostArm where
    pattern : SpecPattern
    steps : List GhostStmt
end

structure Lemma where
  name : QName
  params : List Nat
  locals : List LocalDecl
  requires : List Clause
  ensures : List Clause
  decreases : List Spec
  body : Option (List GhostStmt)
  isPublic : Bool
  span : Span

inductive ConstVal where
  | Unit
  | Bool (x0 : Bool)
  | Int (value : String) (ty : IntTy)
  | Bytes (x0 : List Nat)

inductive Operand where
  | Copy (x0 : Nat)
  | Move (x0 : Nat)
  | Const (x0 : ConstVal)

inductive Proj where
  | Field (x0 : Nat)
  | Index (x0 : Nat)
  | Deref
  | Variant (x0 : Nat)
  | Range (x0 : Nat) (x1 : Nat)

structure Place where
  localId : Nat
  proj : List Proj

inductive Arg where
  | Value (x0 : Operand)
  | Shared (x0 : Place)
  | Mut (x0 : Place)
  | Scratch (x0 : Nat)
  | Const (x0 : Nat)

inductive Pattern where
  | Some (x0 : Option Nat)
  | None
  | Variant (x0 : Nat)
  | Int (x0 : String)
  | Bool (x0 : Bool)
  | Wildcard
  | Bind (variant : Nat) (binds : List (Option Nat))

inductive Callee where
  | Fn (x0 : Nat)

inductive Rvalue where
  | Use (x0 : Operand)
  | Coerce (x0 : Operand)
  | Unary (op : UnOp) (arg : Operand)
  | Binary (op : BinOp) (lhs : Operand) (rhs : Operand)
  | Cast (arg : Operand) (to : IntTy) (wrapping : Bool)
  | Load (x0 : Place)
  | Len (x0 : Place)
  | Struct (ty : Nat) (fields : List Operand)
  | Array (x0 : List Operand)
  | Repeat (elem : Operand) (len : Nat)
  | Some (x0 : Operand)
  | None
  | Variant (ty : Nat) (index : Nat) (fields : List Operand)
  | Tag (x0 : Place)
  | Unbox (x0 : Operand)
  | Unpack (x0 : Operand)

mutual
  structure Stmt where
    kind : StmtKind
    site : Nat
    span : Span

  inductive StmtKind where
    | Let (dst : Nat) (rv : Rvalue)
    | BoundsCheck (dst : Nat) (index : Operand) (place : Place)
    | Assign (place : Place) (src : Operand)
    | Call (dst : Option Nat) (callee : Callee) (args : List Arg) (ghostArgs : List Spec)
    | If (cond : Operand) (thenBlock : List Stmt) (elseBlock : List Stmt)
    | Switch (scrutinee : Operand) (arms : List SwitchArm)
    | While (head : List Stmt) (cond : Operand) (invariants : List Clause)
        (decreases : List Spec) (body : List Stmt) (unroll : Bool)
    | Return (value : Option Operand)
    | Unreachable
    | Ghost (x0 : GhostKind)
    | Break (depth : Nat)
    | Continue (depth : Nat)
    | VariantCheck (place : Place) (variant : Nat)
    | RangeCheck (place : Place) (lo : Operand) (hi : Operand) (loDst : Nat) (hiDst : Nat)
    | Drop (place : Place)
    | Spawn (dst : Nat) (callee : Nat) (args : List Operand)
    | WithLock (dst : Option Nat) (mutex : Place) (callee : Nat) (args : List Arg)

  structure SwitchArm where
    pattern : Pattern
    body : List Stmt
end

structure Func where
  name : QName
  isPublic : Bool
  test : Bool
  inlineAlways : Bool
  clearRegisters : Bool
  contractCases : List String
  params : List Param
  ret : Ty
  locals : List LocalDecl
  requires : List Clause
  ensures : List Clause
  traitContract : Option TraitContract
  decreases : List Spec
  effects : List Effect
  body : Option (List Stmt)
  intrinsic : Option Intrinsic
  mayDiverge : Bool
  span : Span

structure Program where
  package : String
  files : List String
  types : List TypeDef
  consts : List ConstDef
  specFns : List SpecFn
  lemmas : List Lemma
  fns : List Func
  examples : List Example
  entry : Option Nat

end Makoto.S1.Schema
