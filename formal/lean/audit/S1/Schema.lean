import SchemaSyntax
import CoreBytes

/-! A syntax projection for canonical Core JSON. All variants of the
    declaration, type, specification, executable and ghost tables carry
    their typed fields. The reader proposes a tree. Acceptance also
    requires exact reconstruction, including optional fields and spans.
    Tables use zero-based indices. Scope and operator typing still require
    Core validation. -/
namespace Makoto.S1.Schema

open NativeProof.CoreJson Windows

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

private structure Wire (α : Type) where
  read : J → Option α
  emit : α → J

variable {α : Type}

private def dead : Wire α := ⟨fun _ => none, fun _ => .nil⟩

private def Wire.get (w : Wire α) (j : J) (key : String) : Option α :=
  (field j key).bind w.read

private def Wire.defaulted (w : Wire α) (j : J) (key : String) (a : α) : Option α :=
  match field j key with
  | none => some a
  | some x => w.read x

private def vec (w : Wire α) : Wire (List α) where
  read
    | .arr xs => xs.mapM w.read
    | _ => none
  emit xs := .arr (xs.map w.emit)

private def opt (w : Wire α) : Wire (Option α) where
  read
    | .nil => some none
    | j => some <$> w.read j
  emit
    | none => .nil
    | some x => w.emit x

private def pair (w : Wire α) : Wire (α × α) where
  read
    | .arr [x,y] => return (← w.read x, ← w.read y)
    | _ => none
  emit p := .arr [w.emit p.1, w.emit p.2]

private def flag : Wire Bool := ⟨fun | .bool b => some b | _ => none, J.bool⟩
private def text : Wire String := ⟨fun | .str s => some s | _ => none, J.str⟩

private def decimal : Wire String where
  read j := do
    let s ← text.read j
    let digits := match s.toList with | '-' :: ds => ds | ds => ds
    guard (s == "0" || (!digits.isEmpty && digits.head? != some '0' && digits.all Char.isDigit))
    return s
  emit := J.str

private def unsigned (limit : Nat) : Wire Nat where
  read
    | .nat n => if n < limit then some n else none
    | _ => none
  emit := J.nat

private def u32 := unsigned (2^32)
private def u8 := unsigned 256
private def divergeKey := "par" ++ "tial"

-- A budget counts nested nodes of one recursive family, with a new
-- budget at each family boundary. Exhaustion cannot admit a placeholder.
private def depth : Nat := 128

private def Span.wire : Wire Span where
  read := fun j => return ⟨
    (← u32.get j "file"),
    (← u32.get j "lo"),
    (← u32.get j "hi")⟩
  emit := fun x => .obj [("file", u32.emit x.file), ("hi", u32.emit x.hi), ("lo", u32.emit x.lo)]

private def QName.wire : Wire QName where
  read := fun j => return ⟨
    (← text.get j "module"),
    (← text.get j "name")⟩
  emit := fun x => .obj [("module", text.emit x.modName), ("name", text.emit x.name)]

private def TypeOrigin.wire : Wire TypeOrigin where
  read := fun
    | .str "Tuple" => some .Tuple
    | .str "Closure" => some .Closure
    | .str "FnType" => some .FnType
    | .str "Instance" => some .Instance
    | _ => none
  emit := fun
    | .Tuple => .str "Tuple"
    | .Closure => .str "Closure"
    | .FnType => .str "FnType"
    | .Instance => .str "Instance"

private def LocalOrigin.wire : Wire LocalOrigin where
  read := fun
    | .obj [("Source",j)] => return .Source (← text.get j "name") (← u32.get j "shadow")
    | .obj [("Temp", x0)] => return .Temp (← u32.read x0)
    | _ => none
  emit := fun
    | .Source name shadow =>
        .obj [("Source", .obj [("name", text.emit name), ("shadow", u32.emit shadow)])]
    | .Temp x0 => .obj [("Temp", u32.emit x0)]

private def ClauseOrigin.wire : Wire ClauseOrigin where
  read := fun
    | .str "SpecFile" => some .SpecFile
    | .str "Inline" => some .Inline
    | .str "Refinement" => some .Refinement
    | .str "Intrinsic" => some .Intrinsic
    | _ => none
  emit := fun
    | .SpecFile => .str "SpecFile"
    | .Inline => .str "Inline"
    | .Refinement => .str "Refinement"
    | .Intrinsic => .str "Intrinsic"

private def ParamMode.wire : Wire ParamMode where
  read := fun
    | .str "Value" => some .Value
    | .str "Ref" => some .Ref
    | .str "RefMut" => some .RefMut
    | .str "Ghost" => some .Ghost
    | _ => none
  emit := fun
    | .Value => .str "Value"
    | .Ref => .str "Ref"
    | .RefMut => .str "RefMut"
    | .Ghost => .str "Ghost"

private def Effect.wire : Wire Effect where
  read := fun
    | .str "Io" => some .Io
    | .str "Alloc" => some .Alloc
    | .str "Fs" => some .Fs
    | .str "Net" => some .Net
    | .str "Time" => some .Time
    | .str "Rand" => some .Rand
    | .str "Env" => some .Env
    | .str "Thread" => some .Thread
    | _ => none
  emit := fun
    | .Io => .str "Io"
    | .Alloc => .str "Alloc"
    | .Fs => .str "Fs"
    | .Net => .str "Net"
    | .Time => .str "Time"
    | .Rand => .str "Rand"
    | .Env => .str "Env"
    | .Thread => .str "Thread"

private def IntTy.wire : Wire IntTy where
  read := fun
    | .str "U8" => some .U8
    | .str "U16" => some .U16
    | .str "U32" => some .U32
    | .str "U64" => some .U64
    | .str "Usize" => some .Usize
    | .str "I8" => some .I8
    | .str "I16" => some .I16
    | .str "I32" => some .I32
    | .str "I64" => some .I64
    | .str "U128" => some .U128
    | .str "I128" => some .I128
    | _ => none
  emit := fun
    | .U8 => .str "U8"
    | .U16 => .str "U16"
    | .U32 => .str "U32"
    | .U64 => .str "U64"
    | .Usize => .str "Usize"
    | .I8 => .str "I8"
    | .I16 => .str "I16"
    | .I32 => .str "I32"
    | .I64 => .str "I64"
    | .U128 => .str "U128"
    | .I128 => .str "I128"

private def SpecBinOp.wire : Wire SpecBinOp where
  read := fun
    | .str "Add" => some .Add
    | .str "Sub" => some .Sub
    | .str "Mul" => some .Mul
    | .str "Div" => some .Div
    | .str "Mod" => some .Mod
    | .str "Eq" => some .Eq
    | .str "Ne" => some .Ne
    | .str "Lt" => some .Lt
    | .str "Le" => some .Le
    | .str "Gt" => some .Gt
    | .str "Ge" => some .Ge
    | .str "And" => some .And
    | .str "Or" => some .Or
    | .str "Implies" => some .Implies
    | .str "Iff" => some .Iff
    | _ => none
  emit := fun
    | .Add => .str "Add"
    | .Sub => .str "Sub"
    | .Mul => .str "Mul"
    | .Div => .str "Div"
    | .Mod => .str "Mod"
    | .Eq => .str "Eq"
    | .Ne => .str "Ne"
    | .Lt => .str "Lt"
    | .Le => .str "Le"
    | .Gt => .str "Gt"
    | .Ge => .str "Ge"
    | .And => .str "And"
    | .Or => .str "Or"
    | .Implies => .str "Implies"
    | .Iff => .str "Iff"

private def MachineOp.wire : Wire MachineOp where
  read := fun
    | .str "Cast" => some .Cast
    | .str "CastWrap" => some .CastWrap
    | .str "BitAnd" => some .BitAnd
    | .str "BitOr" => some .BitOr
    | .str "BitXor" => some .BitXor
    | .str "BitNot" => some .BitNot
    | .str "Shl" => some .Shl
    | .str "ShlWrap" => some .ShlWrap
    | .str "Shr" => some .Shr
    | .str "AddWrap" => some .AddWrap
    | .str "SubWrap" => some .SubWrap
    | .str "MulWrap" => some .MulWrap
    | _ => none
  emit := fun
    | .Cast => .str "Cast"
    | .CastWrap => .str "CastWrap"
    | .BitAnd => .str "BitAnd"
    | .BitOr => .str "BitOr"
    | .BitXor => .str "BitXor"
    | .BitNot => .str "BitNot"
    | .Shl => .str "Shl"
    | .ShlWrap => .str "ShlWrap"
    | .Shr => .str "Shr"
    | .AddWrap => .str "AddWrap"
    | .SubWrap => .str "SubWrap"
    | .MulWrap => .str "MulWrap"

private def UnOp.wire : Wire UnOp where
  read := fun
    | .str "Neg" => some .Neg
    | .str "Not" => some .Not
    | .str "BitNot" => some .BitNot
    | _ => none
  emit := fun
    | .Neg => .str "Neg"
    | .Not => .str "Not"
    | .BitNot => .str "BitNot"

private def BinOp.wire : Wire BinOp where
  read := fun
    | .str "Add" => some .Add
    | .str "Sub" => some .Sub
    | .str "Mul" => some .Mul
    | .str "AddWrap" => some .AddWrap
    | .str "SubWrap" => some .SubWrap
    | .str "MulWrap" => some .MulWrap
    | .str "Div" => some .Div
    | .str "Rem" => some .Rem
    | .str "Shl" => some .Shl
    | .str "ShlWrap" => some .ShlWrap
    | .str "Shr" => some .Shr
    | .str "BitAnd" => some .BitAnd
    | .str "BitOr" => some .BitOr
    | .str "BitXor" => some .BitXor
    | .str "Eq" => some .Eq
    | .str "Ne" => some .Ne
    | .str "Lt" => some .Lt
    | .str "Le" => some .Le
    | .str "Gt" => some .Gt
    | .str "Ge" => some .Ge
    | _ => none
  emit := fun
    | .Add => .str "Add"
    | .Sub => .str "Sub"
    | .Mul => .str "Mul"
    | .AddWrap => .str "AddWrap"
    | .SubWrap => .str "SubWrap"
    | .MulWrap => .str "MulWrap"
    | .Div => .str "Div"
    | .Rem => .str "Rem"
    | .Shl => .str "Shl"
    | .ShlWrap => .str "ShlWrap"
    | .Shr => .str "Shr"
    | .BitAnd => .str "BitAnd"
    | .BitOr => .str "BitOr"
    | .BitXor => .str "BitXor"
    | .Eq => .str "Eq"
    | .Ne => .str "Ne"
    | .Lt => .str "Lt"
    | .Le => .str "Le"
    | .Gt => .str "Gt"
    | .Ge => .str "Ge"

private def HeapOp.wire : Wire HeapOp where
  read := fun
    | .str "VecNew" => some .VecNew
    | .str "VecTryReserve" => some .VecTryReserve
    | .str "VecPush" => some .VecPush
    | .str "VecPop" => some .VecPop
    | .str "VecInsert" => some .VecInsert
    | .str "VecRemove" => some .VecRemove
    | .str "VecSwapRemove" => some .VecSwapRemove
    | .str "VecTruncate" => some .VecTruncate
    | .str "VecExtendFromSlice" => some .VecExtendFromSlice
    | .str "VecReverse" => some .VecReverse
    | .str "VecCapacity" => some .VecCapacity
    | .str "SliceSwap" => some .SliceSwap
    | .str "BoxTryNew" => some .BoxTryNew
    | .str "SharedTryNew" => some .SharedTryNew
    | .str "SharedClone" => some .SharedClone
    | .str "MemReplace" => some .MemReplace
    | .str "MemSwap" => some .MemSwap
    | .str "VecEnvCopy" => some .VecEnvCopy
    | .str "EnvLookup" => some .EnvLookup
    | _ => none
  emit := fun
    | .VecNew => .str "VecNew"
    | .VecTryReserve => .str "VecTryReserve"
    | .VecPush => .str "VecPush"
    | .VecPop => .str "VecPop"
    | .VecInsert => .str "VecInsert"
    | .VecRemove => .str "VecRemove"
    | .VecSwapRemove => .str "VecSwapRemove"
    | .VecTruncate => .str "VecTruncate"
    | .VecExtendFromSlice => .str "VecExtendFromSlice"
    | .VecReverse => .str "VecReverse"
    | .VecCapacity => .str "VecCapacity"
    | .SliceSwap => .str "SliceSwap"
    | .BoxTryNew => .str "BoxTryNew"
    | .SharedTryNew => .str "SharedTryNew"
    | .SharedClone => .str "SharedClone"
    | .MemReplace => .str "MemReplace"
    | .MemSwap => .str "MemSwap"
    | .VecEnvCopy => .str "VecEnvCopy"
    | .EnvLookup => .str "EnvLookup"

private def SyncOp.wire : Wire SyncOp where
  read := fun
    | .str "TaskJoin" => some .TaskJoin
    | .str "TaskDetach" => some .TaskDetach
    | .str "TaskCancel" => some .TaskCancel
    | .str "TaskYield" => some .TaskYield
    | .str "TaskPark" => some .TaskPark
    | .str "TaskUnpark" => some .TaskUnpark
    | .str "TaskCurrent" => some .TaskCurrent
    | .str "TaskId" => some .TaskId
    | .str "RuntimeWorkers" => some .RuntimeWorkers
    | .str "MutexNew" => some .MutexNew
    | .str "MutexIntoInner" => some .MutexIntoInner
    | .str "AtomicNew" => some .AtomicNew
    | .str "AtomicLoad" => some .AtomicLoad
    | .str "AtomicStore" => some .AtomicStore
    | .str "AtomicSwap" => some .AtomicSwap
    | .str "AtomicCompareExchange" => some .AtomicCompareExchange
    | .str "AtomicFetchAddWrap" => some .AtomicFetchAddWrap
    | .str "AtomicIntoInner" => some .AtomicIntoInner
    | _ => none
  emit := fun
    | .TaskJoin => .str "TaskJoin"
    | .TaskDetach => .str "TaskDetach"
    | .TaskCancel => .str "TaskCancel"
    | .TaskYield => .str "TaskYield"
    | .TaskPark => .str "TaskPark"
    | .TaskUnpark => .str "TaskUnpark"
    | .TaskCurrent => .str "TaskCurrent"
    | .TaskId => .str "TaskId"
    | .RuntimeWorkers => .str "RuntimeWorkers"
    | .MutexNew => .str "MutexNew"
    | .MutexIntoInner => .str "MutexIntoInner"
    | .AtomicNew => .str "AtomicNew"
    | .AtomicLoad => .str "AtomicLoad"
    | .AtomicStore => .str "AtomicStore"
    | .AtomicSwap => .str "AtomicSwap"
    | .AtomicCompareExchange => .str "AtomicCompareExchange"
    | .AtomicFetchAddWrap => .str "AtomicFetchAddWrap"
    | .AtomicIntoInner => .str "AtomicIntoInner"

private def HostOp.wire : Wire HostOp where
  read := fun
    | .str "Arg" => some .Arg
    | .str "Open" => some .Open
    | .str "Read" => some .Read
    | .str "ReadAt" => some .ReadAt
    | .str "Write" => some .Write
    | .str "Sync" => some .Sync
    | .str "Close" => some .Close
    | .str "Temporary" => some .Temporary
    | .str "Mkdir" => some .Mkdir
    | .str "Link" => some .Link
    | .str "Unlink" => some .Unlink
    | .str "DirNext" => some .DirNext
    | .str "Sleep" => some .Sleep
    | .str "SteadyMs" => some .SteadyMs
    | .str "UnixSeconds" => some .UnixSeconds
    | .str "Wipe" => some .Wipe
    | .str "Random" => some .Random
    | .str "Connect" => some .Connect
    | .str "TlsVerified" => some .TlsVerified
    | .str "TlsConnect" => some .TlsConnect
    | .str "TlsPeerDer" => some .TlsPeerDer
    | .str "X25519Public" => some .X25519Public
    | .str "X25519Shared" => some .X25519Shared
    | .str "MlKem768Public" => some .MlKem768Public
    | .str "MlKem768Decap" => some .MlKem768Decap
    | .str "MlDsa65Verify" => some .MlDsa65Verify
    | .str "ChachaSeal" => some .ChachaSeal
    | .str "ChachaOpen" => some .ChachaOpen
    | .str "Argon2id" => some .Argon2id
    | .str "BlsSign" => some .BlsSign
    | .str "FileSnapshot" => some .FileSnapshot
    | .str "EnvGet" => some .EnvGet
    | .str "UnixMs" => some .UnixMs
    | .str "SleepUntil" => some .SleepUntil
    | .str "Listen" => some .Listen
    | .str "LocalPort" => some .LocalPort
    | .str "Accept" => some .Accept
    | .str "Recv" => some .Recv
    | .str "Send" => some .Send
    | .str "Shutdown" => some .Shutdown
    | .str "NetClose" => some .NetClose
    | .str "TlsClient" => some .TlsClient
    | .str "TlsAlpn" => some .TlsAlpn
    | .str "TlsServer" => some .TlsServer
    | .str "HardenProcess" => some .HardenProcess
    | .str "FileStat" => some .FileStat
    | .str "TlsServerNoClientAuth" => some .TlsServerNoClientAuth
    | .str "TcpNodelay" => some .TcpNodelay
    | .str "UnixConnect" => some .UnixConnect
    | .str "PathStat" => some .PathStat
    | .str "SignalWait" => some .SignalWait
    | .str "SteadyNs" => some .SteadyNs
    | _ => none
  emit := fun
    | .Arg => .str "Arg"
    | .Open => .str "Open"
    | .Read => .str "Read"
    | .ReadAt => .str "ReadAt"
    | .Write => .str "Write"
    | .Sync => .str "Sync"
    | .Close => .str "Close"
    | .Temporary => .str "Temporary"
    | .Mkdir => .str "Mkdir"
    | .Link => .str "Link"
    | .Unlink => .str "Unlink"
    | .DirNext => .str "DirNext"
    | .Sleep => .str "Sleep"
    | .SteadyMs => .str "SteadyMs"
    | .UnixSeconds => .str "UnixSeconds"
    | .Wipe => .str "Wipe"
    | .Random => .str "Random"
    | .Connect => .str "Connect"
    | .TlsVerified => .str "TlsVerified"
    | .TlsConnect => .str "TlsConnect"
    | .TlsPeerDer => .str "TlsPeerDer"
    | .X25519Public => .str "X25519Public"
    | .X25519Shared => .str "X25519Shared"
    | .MlKem768Public => .str "MlKem768Public"
    | .MlKem768Decap => .str "MlKem768Decap"
    | .MlDsa65Verify => .str "MlDsa65Verify"
    | .ChachaSeal => .str "ChachaSeal"
    | .ChachaOpen => .str "ChachaOpen"
    | .Argon2id => .str "Argon2id"
    | .BlsSign => .str "BlsSign"
    | .FileSnapshot => .str "FileSnapshot"
    | .EnvGet => .str "EnvGet"
    | .UnixMs => .str "UnixMs"
    | .SleepUntil => .str "SleepUntil"
    | .Listen => .str "Listen"
    | .LocalPort => .str "LocalPort"
    | .Accept => .str "Accept"
    | .Recv => .str "Recv"
    | .Send => .str "Send"
    | .Shutdown => .str "Shutdown"
    | .NetClose => .str "NetClose"
    | .TlsClient => .str "TlsClient"
    | .TlsAlpn => .str "TlsAlpn"
    | .TlsServer => .str "TlsServer"
    | .HardenProcess => .str "HardenProcess"
    | .FileStat => .str "FileStat"
    | .TlsServerNoClientAuth => .str "TlsServerNoClientAuth"
    | .TcpNodelay => .str "TcpNodelay"
    | .UnixConnect => .str "UnixConnect"
    | .PathStat => .str "PathStat"
    | .SignalWait => .str "SignalWait"
    | .SteadyNs => .str "SteadyNs"

theorem host_roundtrip (op : HostOp) :
    HostOp.wire.read (HostOp.wire.emit op) = some op := by
  cases op <;> rfl

private def Intrinsic.wire : Wire Intrinsic where
  read := fun
    | .str "PrintInt" => some .PrintInt
    | .str "PrintUint" => some .PrintUint
    | .str "PrintBool" => some .PrintBool
    | .str "PrintStr" => some .PrintStr
    | .str "Println" => some .Println
    | .str "ReadByte" => some .ReadByte
    | .str "PrintBytes" => some .PrintBytes
    | .str "EprintBytes" => some .EprintBytes
    | .obj [("Host", x0)] => return .Host (← HostOp.wire.read x0)
    | .obj [("Heap", x0)] => return .Heap (← HeapOp.wire.read x0)
    | .obj [("Sync", x0)] => return .Sync (← SyncOp.wire.read x0)
    | _ => none
  emit := fun
    | .PrintInt => .str "PrintInt"
    | .PrintUint => .str "PrintUint"
    | .PrintBool => .str "PrintBool"
    | .PrintStr => .str "PrintStr"
    | .Println => .str "Println"
    | .ReadByte => .str "ReadByte"
    | .PrintBytes => .str "PrintBytes"
    | .EprintBytes => .str "EprintBytes"
    | .Host x0 => .obj [("Host", HostOp.wire.emit x0)]
    | .Heap x0 => .obj [("Heap", HeapOp.wire.emit x0)]
    | .Sync x0 => .obj [("Sync", SyncOp.wire.emit x0)]

private def Ty.wire : Nat → Wire Ty
  | 0 => dead
  | k+1 => {
    read := fun
      | .str "Unit" => some .Unit
      | .str "Bool" => some .Bool
      | .obj [("Int", x0)] => return .Int (← IntTy.wire.read x0)
      | .obj [("Array", .arr [x0, x1])] => return .Array (← (Ty.wire k).read x0) (← u32.read x1)
      | .obj [("Slice", x0)] => return .Slice (← (Ty.wire k).read x0)
      | .obj [("Option", x0)] => return .Option (← (Ty.wire k).read x0)
      | .obj [("Struct", x0)] => return .Struct (← u32.read x0)
      | .obj [("Enum", x0)] => return .Enum (← u32.read x0)
      | .obj [("Refined", x0)] => return .Refined (← u32.read x0)
      | .str "MathInt" => some .MathInt
      | .str "MathNat" => some .MathNat
      | .obj [("Seq", x0)] => return .Seq (← (Ty.wire k).read x0)
      | .obj [("Box", x0)] => return .Box (← (Ty.wire k).read x0)
      | .obj [("Vec", x0)] => return .Vec (← (Ty.wire k).read x0)
      | .obj [("Shared", x0)] => return .Shared (← (Ty.wire k).read x0)
      | .obj [("Mutex", x0)] => return .Mutex (← (Ty.wire k).read x0)
      | .obj [("Atomic", x0)] => return .Atomic (← (Ty.wire k).read x0)
      | .obj [("Task", x0)] => return .Task (← (Ty.wire k).read x0)
      | .obj [("MathMap", .arr [x0, x1])] => return .MathMap (← (Ty.wire k).read x0) (← (Ty.wire k).read x1)
      | .obj [("MathSet", x0)] => return .MathSet (← (Ty.wire k).read x0)
      | _ => none
    emit := fun
      | .Unit => .str "Unit"
      | .Bool => .str "Bool"
      | .Int x0 => .obj [("Int", IntTy.wire.emit x0)]
      | .Array x0 x1 => .obj [("Array", .arr [(Ty.wire k).emit x0, u32.emit x1])]
      | .Slice x0 => .obj [("Slice", (Ty.wire k).emit x0)]
      | .Option x0 => .obj [("Option", (Ty.wire k).emit x0)]
      | .Struct x0 => .obj [("Struct", u32.emit x0)]
      | .Enum x0 => .obj [("Enum", u32.emit x0)]
      | .Refined x0 => .obj [("Refined", u32.emit x0)]
      | .MathInt => .str "MathInt"
      | .MathNat => .str "MathNat"
      | .Seq x0 => .obj [("Seq", (Ty.wire k).emit x0)]
      | .Box x0 => .obj [("Box", (Ty.wire k).emit x0)]
      | .Vec x0 => .obj [("Vec", (Ty.wire k).emit x0)]
      | .Shared x0 => .obj [("Shared", (Ty.wire k).emit x0)]
      | .Mutex x0 => .obj [("Mutex", (Ty.wire k).emit x0)]
      | .Atomic x0 => .obj [("Atomic", (Ty.wire k).emit x0)]
      | .Task x0 => .obj [("Task", (Ty.wire k).emit x0)]
      | .MathMap x0 x1 => .obj [("MathMap", .arr [(Ty.wire k).emit x0, (Ty.wire k).emit x1])]
      | .MathSet x0 => .obj [("MathSet", (Ty.wire k).emit x0)]
  }

private def FieldDef.wire : Wire FieldDef where
  read := fun j => return ⟨
    (← text.get j "name"),
    (← (Ty.wire depth).get j "ty")⟩
  emit := fun x => .obj [("name", text.emit x.name), ("ty", (Ty.wire depth).emit x.ty)]

private def StructDef.wire : Wire StructDef where
  read := fun j => return ⟨
    (← QName.wire.get j "name"),
    (← (vec FieldDef.wire).get j "fields"),
    (← flag.get j "copy"),
    (← flag.defaulted j "linear" false),
    (← (opt TypeOrigin.wire).defaulted j "origin" none),
    (← Span.wire.get j "span")⟩
  emit := fun x => .obj (List.reduceOption [
    some ("copy", flag.emit x.copy),
    some ("fields", (vec FieldDef.wire).emit x.fields),
    if x.linear then some ("linear", flag.emit x.linear) else none,
    some ("name", QName.wire.emit x.name),
    if x.origin.isSome then some ("origin", (opt TypeOrigin.wire).emit x.origin) else none,
    some ("span", Span.wire.emit x.span)])

private def EnumDef.wire : Wire EnumDef where
  read := fun j => return ⟨
    (← QName.wire.get j "name"),
    (← (vec text).get j "variants"),
    (← (vec (vec (Ty.wire depth))).defaulted j "payloads" []),
    (← (opt TypeOrigin.wire).defaulted j "origin" none),
    (← Span.wire.get j "span")⟩
  emit := fun x => .obj (List.reduceOption [
    some ("name", QName.wire.emit x.name),
    if x.origin.isSome then some ("origin", (opt TypeOrigin.wire).emit x.origin) else none,
    if x.payloads.any (fun xs => !xs.isEmpty) then some ("payloads", (vec (vec (Ty.wire depth))).emit x.payloads) else none,
    some ("span", Span.wire.emit x.span),
    some ("variants", (vec text).emit x.variants)])

private def LocalDecl.wire : Wire LocalDecl where
  read := fun j => return ⟨
    (← LocalOrigin.wire.get j "origin"),
    (← (Ty.wire depth).get j "ty"),
    (← flag.get j "ghost"),
    (← flag.get j "mutable"),
    (← Span.wire.get j "span")⟩
  emit := fun x => .obj [
    ("ghost", flag.emit x.ghost),
    ("mutable", flag.emit x.isMutable),
    ("origin", LocalOrigin.wire.emit x.origin),
    ("span", Span.wire.emit x.span),
    ("ty", (Ty.wire depth).emit x.ty)]

private def Param.wire : Wire Param where
  read := fun j => return ⟨
    (← u32.get j "local"),
    (← ParamMode.wire.get j "mode")⟩
  emit := fun x => .obj [("local", u32.emit x.localId), ("mode", ParamMode.wire.emit x.mode)]

mutual
  private def Spec.wire : Nat → Wire Spec
    | 0 => dead
    | k+1 => {
      read := fun j => return ⟨
        (← (SpecKind.wire k).get j "kind"),
        (← (Ty.wire depth).get j "ty"),
        (← Span.wire.get j "span")⟩
      emit := fun x => .obj [
        ("kind", (SpecKind.wire k).emit x.kind),
        ("span", Span.wire.emit x.span),
        ("ty", (Ty.wire depth).emit x.ty)]
    }

  private def SpecKind.wire : Nat → Wire SpecKind
    | 0 => dead
    | k+1 => {
      read := fun
        | .obj [("Local", x0)] => return .Local (← u32.read x0)
        | .obj [("Bound", x0)] => return .Bound (← u32.read x0)
        | .str "SelfValue" => some .SelfValue
        | .str "Result" => some .Result
        | .obj [("Old", x0)] => return .Old (← (Spec.wire k).read x0)
        | .obj [("Int", x0)] => return .Int (← decimal.read x0)
        | .obj [("Bool", x0)] => return .Bool (← flag.read x0)
        | .str "Unit" => some .Unit
        | .obj [("IntMin", x0)] => return .IntMin (← IntTy.wire.read x0)
        | .obj [("IntMax", x0)] => return .IntMax (← IntTy.wire.read x0)
        | .obj [("Lift", x0)] => return .Lift (← (Spec.wire k).read x0)
        | .obj [("Coerce", x0)] => return .Coerce (← (Spec.wire k).read x0)
        | .obj [("Not", x0)] => return .Not (← (Spec.wire k).read x0)
        | .obj [("Neg", x0)] => return .Neg (← (Spec.wire k).read x0)
        | .obj [("Binary", .arr [x0, x1, x2])] =>
            return .Binary (← SpecBinOp.wire.read x0) (← (Spec.wire k).read x1) (← (Spec.wire k).read x2)
        | .obj [("Machine", .arr [x0, x1, x2])] =>
            return .Machine (← MachineOp.wire.read x0) (← IntTy.wire.read x1) (← (vec (Spec.wire k)).read x2)
        | .obj [("Field", .arr [x0, x1])] => return .Field (← (Spec.wire k).read x0) (← u32.read x1)
        | .obj [("View", x0)] => return .View (← (Spec.wire k).read x0)
        | .obj [("SeqLen", x0)] => return .SeqLen (← (Spec.wire k).read x0)
        | .obj [("SeqIndex", .arr [x0, x1])] =>
            return .SeqIndex (← (Spec.wire k).read x0) (← (Spec.wire k).read x1)
        | .obj [("SeqUpdate", .arr [x0, x1, x2])] =>
            return .SeqUpdate (← (Spec.wire k).read x0) (← (Spec.wire k).read x1) (← (Spec.wire k).read x2)
        | .obj [("SeqSubrange", .arr [x0, x1, x2])] =>
            return .SeqSubrange (← (Spec.wire k).read x0) (← (Spec.wire k).read x1) (← (Spec.wire k).read x2)
        | .obj [("SeqPush", .arr [x0, x1])] => return .SeqPush (← (Spec.wire k).read x0) (← (Spec.wire k).read x1)
        | .obj [("SeqConcat", .arr [x0, x1])] =>
            return .SeqConcat (← (Spec.wire k).read x0) (← (Spec.wire k).read x1)
        | .str "SeqEmpty" => some .SeqEmpty
        | .obj [("SeqLit", x0)] => return .SeqLit (← (vec (Spec.wire k)).read x0)
        | .obj [("Call", .arr [x0, x1])] => return .Call (← u32.read x0) (← (vec (Spec.wire k)).read x1)
        | .obj [("If", .arr [x0, x1, x2])] =>
            return .If (← (Spec.wire k).read x0) (← (Spec.wire k).read x1) (← (Spec.wire k).read x2)
        | .obj [("Match", .arr [x0, x1])] =>
            return .Match (← (Spec.wire k).read x0) (← (vec (SpecArm.wire k)).read x1)
        | .obj [("Let", .arr [x0, x1, x2])] =>
            return .Let (← (Binder.wire k).read x0) (← (Spec.wire k).read x1) (← (Spec.wire k).read x2)
        | .obj [("Forall", .arr [x0, x1])] =>
            return .Forall (← (vec (Binder.wire k)).read x0) (← (Spec.wire k).read x1)
        | .obj [("Exists", .arr [x0, x1])] =>
            return .Exists (← (vec (Binder.wire k)).read x0) (← (Spec.wire k).read x1)
        | .obj [("Struct", .arr [x0, x1])] => return .Struct (← u32.read x0) (← (vec (Spec.wire k)).read x1)
        | .obj [("Array", x0)] => return .Array (← (vec (Spec.wire k)).read x0)
        | .obj [("Repeat", .arr [x0, x1])] => return .Repeat (← (Spec.wire k).read x0) (← u32.read x1)
        | .obj [("Some", x0)] => return .Some (← (Spec.wire k).read x0)
        | .str "None" => some .None
        | .obj [("Variant",.arr [x0,x1])] => return .Variant (← u32.read x0) (← u32.read x1) []
        | .obj [("Variant", .arr [x0, x1, x2])] =>
            return .Variant (← u32.read x0) (← u32.read x1) (← (vec (Spec.wire k)).read x2)
        | .str "MapEmpty" => some .MapEmpty
        | .obj [("MapInsert", .arr [x0, x1, x2])] =>
            return .MapInsert (← (Spec.wire k).read x0) (← (Spec.wire k).read x1) (← (Spec.wire k).read x2)
        | .obj [("MapRemove", .arr [x0, x1])] =>
            return .MapRemove (← (Spec.wire k).read x0) (← (Spec.wire k).read x1)
        | .obj [("MapGet", .arr [x0, x1])] => return .MapGet (← (Spec.wire k).read x0) (← (Spec.wire k).read x1)
        | .obj [("MapDom", x0)] => return .MapDom (← (Spec.wire k).read x0)
        | .str "SetEmpty" => some .SetEmpty
        | .obj [("SetInsert", .arr [x0, x1])] =>
            return .SetInsert (← (Spec.wire k).read x0) (← (Spec.wire k).read x1)
        | .obj [("SetRemove", .arr [x0, x1])] =>
            return .SetRemove (← (Spec.wire k).read x0) (← (Spec.wire k).read x1)
        | .obj [("SetContains", .arr [x0, x1])] =>
            return .SetContains (← (Spec.wire k).read x0) (← (Spec.wire k).read x1)
        | .obj [("SetLen", x0)] => return .SetLen (← (Spec.wire k).read x0)
        | .obj [("Tag", x0)] => return .Tag (← (Spec.wire k).read x0)
        | .obj [("Capacity", x0)] => return .Capacity (← (Spec.wire k).read x0)
        | _ => none
      emit := fun
        | .Local x0 => .obj [("Local", u32.emit x0)]
        | .Bound x0 => .obj [("Bound", u32.emit x0)]
        | .SelfValue => .str "SelfValue"
        | .Result => .str "Result"
        | .Old x0 => .obj [("Old", (Spec.wire k).emit x0)]
        | .Int x0 => .obj [("Int", text.emit x0)]
        | .Bool x0 => .obj [("Bool", flag.emit x0)]
        | .Unit => .str "Unit"
        | .IntMin x0 => .obj [("IntMin", IntTy.wire.emit x0)]
        | .IntMax x0 => .obj [("IntMax", IntTy.wire.emit x0)]
        | .Lift x0 => .obj [("Lift", (Spec.wire k).emit x0)]
        | .Coerce x0 => .obj [("Coerce", (Spec.wire k).emit x0)]
        | .Not x0 => .obj [("Not", (Spec.wire k).emit x0)]
        | .Neg x0 => .obj [("Neg", (Spec.wire k).emit x0)]
        | .Binary x0 x1 x2 =>
            .obj [("Binary", .arr [SpecBinOp.wire.emit x0, (Spec.wire k).emit x1, (Spec.wire k).emit x2])]
        | .Machine x0 x1 x2 =>
            .obj [("Machine", .arr [MachineOp.wire.emit x0, IntTy.wire.emit x1, (vec (Spec.wire k)).emit x2])]
        | .Field x0 x1 => .obj [("Field", .arr [(Spec.wire k).emit x0, u32.emit x1])]
        | .View x0 => .obj [("View", (Spec.wire k).emit x0)]
        | .SeqLen x0 => .obj [("SeqLen", (Spec.wire k).emit x0)]
        | .SeqIndex x0 x1 => .obj [("SeqIndex", .arr [(Spec.wire k).emit x0, (Spec.wire k).emit x1])]
        | .SeqUpdate x0 x1 x2 =>
            .obj [("SeqUpdate", .arr [(Spec.wire k).emit x0, (Spec.wire k).emit x1, (Spec.wire k).emit x2])]
        | .SeqSubrange x0 x1 x2 =>
            .obj [("SeqSubrange", .arr [(Spec.wire k).emit x0, (Spec.wire k).emit x1, (Spec.wire k).emit x2])]
        | .SeqPush x0 x1 => .obj [("SeqPush", .arr [(Spec.wire k).emit x0, (Spec.wire k).emit x1])]
        | .SeqConcat x0 x1 => .obj [("SeqConcat", .arr [(Spec.wire k).emit x0, (Spec.wire k).emit x1])]
        | .SeqEmpty => .str "SeqEmpty"
        | .SeqLit x0 => .obj [("SeqLit", (vec (Spec.wire k)).emit x0)]
        | .Call x0 x1 => .obj [("Call", .arr [u32.emit x0, (vec (Spec.wire k)).emit x1])]
        | .If x0 x1 x2 =>
            .obj [("If", .arr [(Spec.wire k).emit x0, (Spec.wire k).emit x1, (Spec.wire k).emit x2])]
        | .Match x0 x1 => .obj [("Match", .arr [(Spec.wire k).emit x0, (vec (SpecArm.wire k)).emit x1])]
        | .Let x0 x1 x2 =>
            .obj [("Let", .arr [(Binder.wire k).emit x0, (Spec.wire k).emit x1, (Spec.wire k).emit x2])]
        | .Forall x0 x1 => .obj [("Forall", .arr [(vec (Binder.wire k)).emit x0, (Spec.wire k).emit x1])]
        | .Exists x0 x1 => .obj [("Exists", .arr [(vec (Binder.wire k)).emit x0, (Spec.wire k).emit x1])]
        | .Struct x0 x1 => .obj [("Struct", .arr [u32.emit x0, (vec (Spec.wire k)).emit x1])]
        | .Array x0 => .obj [("Array", (vec (Spec.wire k)).emit x0)]
        | .Repeat x0 x1 => .obj [("Repeat", .arr [(Spec.wire k).emit x0, u32.emit x1])]
        | .Some x0 => .obj [("Some", (Spec.wire k).emit x0)]
        | .None => .str "None"
        | .Variant x0 x1 [] => .obj [("Variant",.arr [u32.emit x0,u32.emit x1])]
        | .Variant x0 x1 x2 => .obj [("Variant", .arr [u32.emit x0, u32.emit x1, (vec (Spec.wire k)).emit x2])]
        | .MapEmpty => .str "MapEmpty"
        | .MapInsert x0 x1 x2 =>
            .obj [("MapInsert", .arr [(Spec.wire k).emit x0, (Spec.wire k).emit x1, (Spec.wire k).emit x2])]
        | .MapRemove x0 x1 => .obj [("MapRemove", .arr [(Spec.wire k).emit x0, (Spec.wire k).emit x1])]
        | .MapGet x0 x1 => .obj [("MapGet", .arr [(Spec.wire k).emit x0, (Spec.wire k).emit x1])]
        | .MapDom x0 => .obj [("MapDom", (Spec.wire k).emit x0)]
        | .SetEmpty => .str "SetEmpty"
        | .SetInsert x0 x1 => .obj [("SetInsert", .arr [(Spec.wire k).emit x0, (Spec.wire k).emit x1])]
        | .SetRemove x0 x1 => .obj [("SetRemove", .arr [(Spec.wire k).emit x0, (Spec.wire k).emit x1])]
        | .SetContains x0 x1 => .obj [("SetContains", .arr [(Spec.wire k).emit x0, (Spec.wire k).emit x1])]
        | .SetLen x0 => .obj [("SetLen", (Spec.wire k).emit x0)]
        | .Tag x0 => .obj [("Tag", (Spec.wire k).emit x0)]
        | .Capacity x0 => .obj [("Capacity", (Spec.wire k).emit x0)]
    }

  private def Binder.wire : Nat → Wire Binder
    | 0 => dead
    | k+1 => {
      read := fun j => return ⟨
        (← u32.get j "id"),
        (← text.get j "name"),
        (← (Ty.wire depth).get j "ty"),
        (← (opt (pair (Spec.wire k))).get j "range")⟩
      emit := fun x => .obj [
        ("id", u32.emit x.id),
        ("name", text.emit x.name),
        ("range", (opt (pair (Spec.wire k))).emit x.range),
        ("ty", (Ty.wire depth).emit x.ty)]
    }

  private def SpecArm.wire : Nat → Wire SpecArm
    | 0 => dead
    | k+1 => {
      read := fun j => return ⟨
        (← (SpecPattern.wire k).get j "pattern"),
        (← (Spec.wire k).get j "body")⟩
      emit := fun x => .obj [
        ("body", (Spec.wire k).emit x.body),
        ("pattern", (SpecPattern.wire k).emit x.pattern)]
    }

  private def SpecPattern.wire : Nat → Wire SpecPattern
    | 0 => dead
    | k+1 => {
      read := fun
        | .obj [("Some", x0)] => return .Some (← (opt (Binder.wire k)).read x0)
        | .str "None" => some .None
        | .obj [("Variant", x0)] => return .Variant (← u32.read x0)
        | .obj [("Int", x0)] => return .Int (← decimal.read x0)
        | .obj [("Bool", x0)] => return .Bool (← flag.read x0)
        | .str "Wildcard" => some .Wildcard
        | .obj [("Bind",j)] => return (.Bind
            (← u32.get j "variant")
            (← (vec (opt (Binder.wire k))).get j "binders"))
        | _ => none
      emit := fun
        | .Some x0 => .obj [("Some", (opt (Binder.wire k)).emit x0)]
        | .None => .str "None"
        | .Variant x0 => .obj [("Variant", u32.emit x0)]
        | .Int x0 => .obj [("Int", text.emit x0)]
        | .Bool x0 => .obj [("Bool", flag.emit x0)]
        | .Wildcard => .str "Wildcard"
        | .Bind variant binders =>
            .obj [("Bind", .obj [
              ("binders", (vec (opt (Binder.wire k))).emit binders),
              ("variant", u32.emit variant)])]
    }
end

private def RefineDef.wire : Wire RefineDef where
  read := fun j => return ⟨
    (← QName.wire.get j "name"),
    (← (Ty.wire depth).get j "base"),
    (← (Spec.wire depth).get j "pred"),
    (← Span.wire.get j "span")⟩
  emit := fun x => .obj [
    ("base", (Ty.wire depth).emit x.base),
    ("name", QName.wire.emit x.name),
    ("pred", (Spec.wire depth).emit x.pred),
    ("span", Span.wire.emit x.span)]

private def TypeDef.wire : Wire TypeDef where
  read := fun
    | .obj [("Struct", x0)] => return .Struct (← StructDef.wire.read x0)
    | .obj [("Enum", x0)] => return .Enum (← EnumDef.wire.read x0)
    | .obj [("Refine", x0)] => return .Refine (← RefineDef.wire.read x0)
    | _ => none
  emit := fun
    | .Struct x0 => .obj [("Struct", StructDef.wire.emit x0)]
    | .Enum x0 => .obj [("Enum", EnumDef.wire.emit x0)]
    | .Refine x0 => .obj [("Refine", RefineDef.wire.emit x0)]

private def ConstDef.wire : Wire ConstDef where
  read := fun j => return ⟨
    (← QName.wire.get j "name"),
    (← (Ty.wire depth).get j "ty"),
    (← (Spec.wire depth).get j "value"),
    (← flag.get j "public"),
    (← Span.wire.get j "span")⟩
  emit := fun x => .obj [
    ("name", QName.wire.emit x.name),
    ("public", flag.emit x.isPublic),
    ("span", Span.wire.emit x.span),
    ("ty", (Ty.wire depth).emit x.ty),
    ("value", (Spec.wire depth).emit x.value)]

private def Clause.wire : Wire Clause where
  read := fun j => return ⟨
    (← (Spec.wire depth).get j "prop"),
    (← ClauseOrigin.wire.get j "origin"),
    (← Span.wire.get j "span")⟩
  emit := fun x => .obj [
    ("origin", ClauseOrigin.wire.emit x.origin),
    ("prop", (Spec.wire depth).emit x.prop),
    ("span", Span.wire.emit x.span)]

private def SpecFn.wire : Wire SpecFn where
  read := fun j => return ⟨
    (← QName.wire.get j "name"),
    (← (vec u32).get j "params"),
    (← (vec LocalDecl.wire).get j "locals"),
    (← (Ty.wire depth).get j "ret"),
    (← (vec Clause.wire).get j "requires"),
    (← (vec (Spec.wire depth)).get j "decreases"),
    (← (Spec.wire depth).get j "body"),
    (← flag.get j "recursive"),
    (← flag.get j "sealed"),
    (← flag.get j "public"),
    (← Span.wire.get j "span")⟩
  emit := fun x => .obj [
    ("body", (Spec.wire depth).emit x.body),
    ("decreases", (vec (Spec.wire depth)).emit x.decreases),
    ("locals", (vec LocalDecl.wire).emit x.locals),
    ("name", QName.wire.emit x.name),
    ("params", (vec u32).emit x.params),
    ("public", flag.emit x.isPublic),
    ("recursive", flag.emit x.recursive),
    ("requires", (vec Clause.wire).emit x.requires),
    ("ret", (Ty.wire depth).emit x.ret),
    ("sealed", flag.emit x.isSealed),
    ("span", Span.wire.emit x.span)]

private def TraitContract.wire : Wire TraitContract where
  read := fun j => return ⟨
    (← (vec Clause.wire).get j "requires"),
    (← (vec Clause.wire).get j "ensures")⟩
  emit := fun x => .obj [
    ("ensures", (vec Clause.wire).emit x.ensures),
    ("requires", (vec Clause.wire).emit x.requires)]

private def ExampleArg.wire : Wire ExampleArg where
  read := fun j => return ⟨
    (← (Spec.wire depth).get j "before"),
    (← (opt (Spec.wire depth)).get j "after")⟩
  emit := fun x => .obj [
    ("after", (opt (Spec.wire depth)).emit x.after),
    ("before", (Spec.wire depth).emit x.before)]

private def Example.wire : Wire Example where
  read := fun j => return ⟨
    (← QName.wire.get j "name"),
    (← u32.get j "callee"),
    (← (vec ExampleArg.wire).get j "args"),
    (← (opt (Spec.wire depth)).get j "outcome"),
    (← flag.get j "positive"),
    (← Span.wire.get j "span")⟩
  emit := fun x => .obj [
    ("args", (vec ExampleArg.wire).emit x.args),
    ("callee", u32.emit x.callee),
    ("name", QName.wire.emit x.name),
    ("outcome", (opt (Spec.wire depth)).emit x.outcome),
    ("positive", flag.emit x.positive),
    ("span", Span.wire.emit x.span)]

private def Hint.wire : Wire Hint where
  read := fun
    | .str "Auto" => some .Auto
    | .str "Arith" => some .Arith
    | .str "Bits" => some .Bits
    | .str "Compute" => some .Compute
    | .obj [("Unfold", x0)] => return .Unfold (← (vec u32).read x0)
    | _ => none
  emit := fun
    | .Auto => .str "Auto"
    | .Arith => .str "Arith"
    | .Bits => .str "Bits"
    | .Compute => .str "Compute"
    | .Unfold x0 => .obj [("Unfold", (vec u32).emit x0)]

mutual
  private def GhostStmt.wire : Nat → Wire GhostStmt
    | 0 => dead
    | k+1 => {
      read := fun j => return ⟨
        (← (GhostKind.wire k).get j "kind"),
        (← u32.get j "site"),
        (← Span.wire.get j "span")⟩
      emit := fun x => .obj [
        ("kind", (GhostKind.wire k).emit x.kind),
        ("site", u32.emit x.site),
        ("span", Span.wire.emit x.span)]
    }

  private def GhostKind.wire : Nat → Wire GhostKind
    | 0 => dead
    | k+1 => {
      read := fun
        | .obj [("Assert",j)] => return .Assert (← (Spec.wire depth).get j "prop") (← Hint.wire.get j "hint")
        | .obj [("AssertBy",j)] => return (.AssertBy
            (← (Spec.wire depth).get j "prop")
            (← (vec (GhostStmt.wire k)).get j "steps"))
        | .obj [("AssertForall",j)] => return (.AssertForall
            (← (vec (Binder.wire depth)).get j "binders")
            (← (opt (Spec.wire depth)).get j "guard")
            (← (Spec.wire depth).get j "prop")
            (← (vec (GhostStmt.wire k)).get j "steps"))
        | .obj [("Assume",j)] => return .Assume (← (Spec.wire depth).get j "prop")
        | .obj [("Let",j)] => return .Let (← u32.get j "dst") (← (Spec.wire depth).get j "value")
        | .obj [("LemmaCall",j)] => return (.LemmaCall
            (← u32.get j "lemma")
            (← (vec (Spec.wire depth)).get j "args"))
        | .obj [("If",j)] => return (.If
            (← (Spec.wire depth).get j "cond")
            (← (vec (GhostStmt.wire k)).get j "then_steps")
            (← (vec (GhostStmt.wire k)).get j "else_steps"))
        | .obj [("Match",j)] => return (.Match
            (← (Spec.wire depth).get j "scrutinee")
            (← (vec (GhostArm.wire k)).get j "arms"))
        | _ => none
      emit := fun
        | .Assert prop hint =>
            .obj [("Assert", .obj [("hint", Hint.wire.emit hint), ("prop", (Spec.wire depth).emit prop)])]
        | .AssertBy prop steps =>
            .obj [("AssertBy", .obj [
              ("prop", (Spec.wire depth).emit prop),
              ("steps", (vec (GhostStmt.wire k)).emit steps)])]
        | .AssertForall binders guard prop steps =>
            .obj [("AssertForall", .obj [
              ("binders", (vec (Binder.wire depth)).emit binders),
              ("guard", (opt (Spec.wire depth)).emit guard),
              ("prop", (Spec.wire depth).emit prop),
              ("steps", (vec (GhostStmt.wire k)).emit steps)])]
        | .Assume prop =>
            .obj [("Assume", .obj [("prop", (Spec.wire depth).emit prop)])]
        | .Let dst value =>
            .obj [("Let", .obj [("dst", u32.emit dst), ("value", (Spec.wire depth).emit value)])]
        | .LemmaCall lemma args =>
            .obj [("LemmaCall", .obj [("args", (vec (Spec.wire depth)).emit args), ("lemma", u32.emit lemma)])]
        | .If cond thenSteps elseSteps =>
            .obj [("If", .obj [
              ("cond", (Spec.wire depth).emit cond),
              ("else_steps", (vec (GhostStmt.wire k)).emit elseSteps),
              ("then_steps", (vec (GhostStmt.wire k)).emit thenSteps)])]
        | .Match scrutinee arms =>
            .obj [("Match", .obj [
              ("arms", (vec (GhostArm.wire k)).emit arms),
              ("scrutinee", (Spec.wire depth).emit scrutinee)])]
    }

  private def GhostArm.wire : Nat → Wire GhostArm
    | 0 => dead
    | k+1 => {
      read := fun j => return ⟨
        (← (SpecPattern.wire depth).get j "pattern"),
        (← (vec (GhostStmt.wire k)).get j "steps")⟩
      emit := fun x => .obj [
        ("pattern", (SpecPattern.wire depth).emit x.pattern),
        ("steps", (vec (GhostStmt.wire k)).emit x.steps)]
    }
end

private def Lemma.wire : Wire Lemma where
  read := fun j => return ⟨
    (← QName.wire.get j "name"),
    (← (vec u32).get j "params"),
    (← (vec LocalDecl.wire).get j "locals"),
    (← (vec Clause.wire).get j "requires"),
    (← (vec Clause.wire).get j "ensures"),
    (← (vec (Spec.wire depth)).get j "decreases"),
    (← (opt (vec (GhostStmt.wire depth))).get j "body"),
    (← flag.get j "public"),
    (← Span.wire.get j "span")⟩
  emit := fun x => .obj [
    ("body", (opt (vec (GhostStmt.wire depth))).emit x.body),
    ("decreases", (vec (Spec.wire depth)).emit x.decreases),
    ("ensures", (vec Clause.wire).emit x.ensures),
    ("locals", (vec LocalDecl.wire).emit x.locals),
    ("name", QName.wire.emit x.name),
    ("params", (vec u32).emit x.params),
    ("public", flag.emit x.isPublic),
    ("requires", (vec Clause.wire).emit x.requires),
    ("span", Span.wire.emit x.span)]

private def ConstVal.wire : Wire ConstVal where
  read := fun
    | .str "Unit" => some .Unit
    | .obj [("Bool", x0)] => return .Bool (← flag.read x0)
    | .obj [("Int",j)] => return .Int (← decimal.get j "value") (← IntTy.wire.get j "ty")
    | .obj [("Bytes", x0)] => return .Bytes (← (vec u8).read x0)
    | _ => none
  emit := fun
    | .Unit => .str "Unit"
    | .Bool x0 => .obj [("Bool", flag.emit x0)]
    | .Int value ty =>
        .obj [("Int", .obj [("ty", IntTy.wire.emit ty), ("value", text.emit value)])]
    | .Bytes x0 => .obj [("Bytes", (vec u8).emit x0)]

private def Operand.wire : Wire Operand where
  read := fun
    | .obj [("Copy", x0)] => return .Copy (← u32.read x0)
    | .obj [("Move", x0)] => return .Move (← u32.read x0)
    | .obj [("Const", x0)] => return .Const (← ConstVal.wire.read x0)
    | _ => none
  emit := fun
    | .Copy x0 => .obj [("Copy", u32.emit x0)]
    | .Move x0 => .obj [("Move", u32.emit x0)]
    | .Const x0 => .obj [("Const", ConstVal.wire.emit x0)]

private def Proj.wire : Wire Proj where
  read := fun
    | .obj [("Field", x0)] => return .Field (← u32.read x0)
    | .obj [("Index", x0)] => return .Index (← u32.read x0)
    | .str "Deref" => some .Deref
    | .obj [("Variant", x0)] => return .Variant (← u32.read x0)
    | .obj [("Range", .arr [x0, x1])] => return .Range (← u32.read x0) (← u32.read x1)
    | _ => none
  emit := fun
    | .Field x0 => .obj [("Field", u32.emit x0)]
    | .Index x0 => .obj [("Index", u32.emit x0)]
    | .Deref => .str "Deref"
    | .Variant x0 => .obj [("Variant", u32.emit x0)]
    | .Range x0 x1 => .obj [("Range", .arr [u32.emit x0, u32.emit x1])]

private def Place.wire : Wire Place where
  read := fun j => return ⟨
    (← u32.get j "local"),
    (← (vec Proj.wire).get j "proj")⟩
  emit := fun x => .obj [("local", u32.emit x.localId), ("proj", (vec Proj.wire).emit x.proj)]

private def Arg.wire : Wire Arg where
  read := fun
    | .obj [("Value", x0)] => return .Value (← Operand.wire.read x0)
    | .obj [("Shared", x0)] => return .Shared (← Place.wire.read x0)
    | .obj [("Mut", x0)] => return .Mut (← Place.wire.read x0)
    | .obj [("Scratch", x0)] => return .Scratch (← u32.read x0)
    | .obj [("Const", x0)] => return .Const (← u32.read x0)
    | _ => none
  emit := fun
    | .Value x0 => .obj [("Value", Operand.wire.emit x0)]
    | .Shared x0 => .obj [("Shared", Place.wire.emit x0)]
    | .Mut x0 => .obj [("Mut", Place.wire.emit x0)]
    | .Scratch x0 => .obj [("Scratch", u32.emit x0)]
    | .Const x0 => .obj [("Const", u32.emit x0)]

private def Pattern.wire : Wire Pattern where
  read := fun
    | .obj [("Some", x0)] => return .Some (← (opt u32).read x0)
    | .str "None" => some .None
    | .obj [("Variant", x0)] => return .Variant (← u32.read x0)
    | .obj [("Int", x0)] => return .Int (← decimal.read x0)
    | .obj [("Bool", x0)] => return .Bool (← flag.read x0)
    | .str "Wildcard" => some .Wildcard
    | .obj [("Bind",j)] => return .Bind (← u32.get j "variant") (← (vec (opt u32)).get j "binds")
    | _ => none
  emit := fun
    | .Some x0 => .obj [("Some", (opt u32).emit x0)]
    | .None => .str "None"
    | .Variant x0 => .obj [("Variant", u32.emit x0)]
    | .Int x0 => .obj [("Int", text.emit x0)]
    | .Bool x0 => .obj [("Bool", flag.emit x0)]
    | .Wildcard => .str "Wildcard"
    | .Bind variant binds =>
        .obj [("Bind", .obj [("binds", (vec (opt u32)).emit binds), ("variant", u32.emit variant)])]

private def Callee.wire : Wire Callee where
  read := fun
    | .obj [("Fn", x0)] => return .Fn (← u32.read x0)
    | _ => none
  emit := fun
    | .Fn x0 => .obj [("Fn", u32.emit x0)]

private def Rvalue.wire : Wire Rvalue where
  read := fun
    | .obj [("Use", x0)] => return .Use (← Operand.wire.read x0)
    | .obj [("Coerce", x0)] => return .Coerce (← Operand.wire.read x0)
    | .obj [("Unary",j)] => return .Unary (← UnOp.wire.get j "op") (← Operand.wire.get j "arg")
    | .obj [("Binary",j)] => return (.Binary
        (← BinOp.wire.get j "op")
        (← Operand.wire.get j "lhs")
        (← Operand.wire.get j "rhs"))
    | .obj [("Cast",j)] => return (.Cast
        (← Operand.wire.get j "arg")
        (← IntTy.wire.get j "to")
        (← flag.get j "wrapping"))
    | .obj [("Load", x0)] => return .Load (← Place.wire.read x0)
    | .obj [("Len", x0)] => return .Len (← Place.wire.read x0)
    | .obj [("Struct",j)] => return .Struct (← u32.get j "ty") (← (vec Operand.wire).get j "fields")
    | .obj [("Array", x0)] => return .Array (← (vec Operand.wire).read x0)
    | .obj [("Repeat",j)] => return .Repeat (← Operand.wire.get j "elem") (← u32.get j "len")
    | .obj [("Some", x0)] => return .Some (← Operand.wire.read x0)
    | .str "None" => some .None
    | .obj [("Variant",j)] => return (.Variant
        (← u32.get j "ty")
        (← u32.get j "index")
        (← (vec Operand.wire).defaulted j "fields" []))
    | .obj [("Tag", x0)] => return .Tag (← Place.wire.read x0)
    | .obj [("Unbox", x0)] => return .Unbox (← Operand.wire.read x0)
    | .obj [("Unpack", x0)] => return .Unpack (← Operand.wire.read x0)
    | _ => none
  emit := fun
    | .Use x0 => .obj [("Use", Operand.wire.emit x0)]
    | .Coerce x0 => .obj [("Coerce", Operand.wire.emit x0)]
    | .Unary op arg =>
        .obj [("Unary", .obj [("arg", Operand.wire.emit arg), ("op", UnOp.wire.emit op)])]
    | .Binary op lhs rhs =>
        .obj [("Binary", .obj [
          ("lhs", Operand.wire.emit lhs),
          ("op", BinOp.wire.emit op),
          ("rhs", Operand.wire.emit rhs)])]
    | .Cast arg to wrapping =>
        .obj [("Cast", .obj [
          ("arg", Operand.wire.emit arg),
          ("to", IntTy.wire.emit to),
          ("wrapping", flag.emit wrapping)])]
    | .Load x0 => .obj [("Load", Place.wire.emit x0)]
    | .Len x0 => .obj [("Len", Place.wire.emit x0)]
    | .Struct ty fields =>
        .obj [("Struct", .obj [("fields", (vec Operand.wire).emit fields), ("ty", u32.emit ty)])]
    | .Array x0 => .obj [("Array", (vec Operand.wire).emit x0)]
    | .Repeat elem len =>
        .obj [("Repeat", .obj [("elem", Operand.wire.emit elem), ("len", u32.emit len)])]
    | .Some x0 => .obj [("Some", Operand.wire.emit x0)]
    | .None => .str "None"
    | .Variant ty index fields =>
        .obj [("Variant", .obj (List.reduceOption [
          if !fields.isEmpty then some ("fields", (vec Operand.wire).emit fields) else none,
          some ("index", u32.emit index),
          some ("ty", u32.emit ty)]))]
    | .Tag x0 => .obj [("Tag", Place.wire.emit x0)]
    | .Unbox x0 => .obj [("Unbox", Operand.wire.emit x0)]
    | .Unpack x0 => .obj [("Unpack", Operand.wire.emit x0)]

mutual
  private def Stmt.wire : Nat → Wire Stmt
    | 0 => dead
    | k+1 => {
      read := fun j => return ⟨
        (← (StmtKind.wire k).get j "kind"),
        (← u32.get j "site"),
        (← Span.wire.get j "span")⟩
      emit := fun x => .obj [
        ("kind", (StmtKind.wire k).emit x.kind),
        ("site", u32.emit x.site),
        ("span", Span.wire.emit x.span)]
    }

  private def StmtKind.wire : Nat → Wire StmtKind
    | 0 => dead
    | k+1 => {
      read := fun
        | .obj [("Let",j)] => return .Let (← u32.get j "dst") (← Rvalue.wire.get j "rv")
        | .obj [("BoundsCheck",j)] => return (.BoundsCheck
            (← u32.get j "dst")
            (← Operand.wire.get j "index")
            (← Place.wire.get j "place"))
        | .obj [("Assign",j)] => return .Assign (← Place.wire.get j "place") (← Operand.wire.get j "src")
        | .obj [("Call",j)] => return (.Call
            (← (opt u32).get j "dst")
            (← Callee.wire.get j "callee")
            (← (vec Arg.wire).get j "args")
            (← (vec (Spec.wire depth)).get j "ghost_args"))
        | .obj [("If",j)] => return (.If
            (← Operand.wire.get j "cond")
            (← (vec (Stmt.wire k)).get j "then_block")
            (← (vec (Stmt.wire k)).get j "else_block"))
        | .obj [("Switch",j)] => return (.Switch
            (← Operand.wire.get j "scrutinee")
            (← (vec (SwitchArm.wire k)).get j "arms"))
        | .obj [("While",j)] => return (.While
            (← (vec (Stmt.wire k)).get j "head")
            (← Operand.wire.get j "cond")
            (← (vec Clause.wire).get j "invariants")
            (← (vec (Spec.wire depth)).get j "decreases")
            (← (vec (Stmt.wire k)).get j "body")
            (← flag.defaulted j "unroll" false))
        | .obj [("Return",j)] => return .Return (← (opt Operand.wire).get j "value")
        | .str "Unreachable" => some .Unreachable
        | .obj [("Ghost", x0)] => return .Ghost (← (GhostKind.wire depth).read x0)
        | .obj [("Break",j)] => return .Break (← u32.get j "depth")
        | .obj [("Continue",j)] => return .Continue (← u32.get j "depth")
        | .obj [("VariantCheck",j)] => return (.VariantCheck
            (← Place.wire.get j "place")
            (← u32.get j "variant"))
        | .obj [("RangeCheck",j)] => return (.RangeCheck
            (← Place.wire.get j "place")
            (← Operand.wire.get j "lo")
            (← Operand.wire.get j "hi")
            (← u32.get j "lo_dst")
            (← u32.get j "hi_dst"))
        | .obj [("Drop",j)] => return .Drop (← Place.wire.get j "place")
        | .obj [("Spawn",j)] => return (.Spawn
            (← u32.get j "dst")
            (← u32.get j "callee")
            (← (vec Operand.wire).get j "args"))
        | .obj [("WithLock",j)] => return (.WithLock
            (← (opt u32).get j "dst")
            (← Place.wire.get j "mutex")
            (← u32.get j "callee")
            (← (vec Arg.wire).get j "args"))
        | _ => none
      emit := fun
        | .Let dst rv =>
            .obj [("Let", .obj [("dst", u32.emit dst), ("rv", Rvalue.wire.emit rv)])]
        | .BoundsCheck dst index place =>
            .obj [("BoundsCheck", .obj [
              ("dst", u32.emit dst),
              ("index", Operand.wire.emit index),
              ("place", Place.wire.emit place)])]
        | .Assign place src =>
            .obj [("Assign", .obj [("place", Place.wire.emit place), ("src", Operand.wire.emit src)])]
        | .Call dst callee args ghostArgs =>
            .obj [("Call", .obj [
              ("args", (vec Arg.wire).emit args),
              ("callee", Callee.wire.emit callee),
              ("dst", (opt u32).emit dst),
              ("ghost_args", (vec (Spec.wire depth)).emit ghostArgs)])]
        | .If cond thenBlock elseBlock =>
            .obj [("If", .obj [
              ("cond", Operand.wire.emit cond),
              ("else_block", (vec (Stmt.wire k)).emit elseBlock),
              ("then_block", (vec (Stmt.wire k)).emit thenBlock)])]
        | .Switch scrutinee arms =>
            .obj [("Switch", .obj [
              ("arms", (vec (SwitchArm.wire k)).emit arms),
              ("scrutinee", Operand.wire.emit scrutinee)])]
        | .While head cond invariants decreases body unroll =>
            .obj [("While", .obj (List.reduceOption [
              some ("body", (vec (Stmt.wire k)).emit body),
              some ("cond", Operand.wire.emit cond),
              some ("decreases", (vec (Spec.wire depth)).emit decreases),
              some ("head", (vec (Stmt.wire k)).emit head),
              some ("invariants", (vec Clause.wire).emit invariants),
              if unroll then some ("unroll", flag.emit unroll) else none]))]
        | .Return value =>
            .obj [("Return", .obj [("value", (opt Operand.wire).emit value)])]
        | .Unreachable => .str "Unreachable"
        | .Ghost x0 => .obj [("Ghost", (GhostKind.wire depth).emit x0)]
        | .Break depth =>
            .obj [("Break", .obj [("depth", u32.emit depth)])]
        | .Continue depth =>
            .obj [("Continue", .obj [("depth", u32.emit depth)])]
        | .VariantCheck place variant =>
            .obj [("VariantCheck", .obj [("place", Place.wire.emit place), ("variant", u32.emit variant)])]
        | .RangeCheck place lo hi loDst hiDst =>
            .obj [("RangeCheck", .obj [
              ("hi", Operand.wire.emit hi),
              ("hi_dst", u32.emit hiDst),
              ("lo", Operand.wire.emit lo),
              ("lo_dst", u32.emit loDst),
              ("place", Place.wire.emit place)])]
        | .Drop place =>
            .obj [("Drop", .obj [("place", Place.wire.emit place)])]
        | .Spawn dst callee args =>
            .obj [("Spawn", .obj [
              ("args", (vec Operand.wire).emit args),
              ("callee", u32.emit callee),
              ("dst", u32.emit dst)])]
        | .WithLock dst mutex callee args =>
            .obj [("WithLock", .obj [
              ("args", (vec Arg.wire).emit args),
              ("callee", u32.emit callee),
              ("dst", (opt u32).emit dst),
              ("mutex", Place.wire.emit mutex)])]
    }

  private def SwitchArm.wire : Nat → Wire SwitchArm
    | 0 => dead
    | k+1 => {
      read := fun j => return ⟨
        (← Pattern.wire.get j "pattern"),
        (← (vec (Stmt.wire k)).get j "body")⟩
      emit := fun x => .obj [
        ("body", (vec (Stmt.wire k)).emit x.body),
        ("pattern", Pattern.wire.emit x.pattern)]
    }
end

private def Func.wire : Wire Func where
  read := fun j => return ⟨
    (← QName.wire.get j "name"),
    (← flag.get j "public"),
    (← flag.get j "test"),
    (← flag.defaulted j "inline_always" false),
    (← flag.defaulted j "clear_registers" false),
    (← (vec text).defaulted j "contract_cases" []),
    (← (vec Param.wire).get j "params"),
    (← (Ty.wire depth).get j "ret"),
    (← (vec LocalDecl.wire).get j "locals"),
    (← (vec Clause.wire).get j "requires"),
    (← (vec Clause.wire).get j "ensures"),
    (← (opt TraitContract.wire).defaulted j "trait_contract" none),
    (← (vec (Spec.wire depth)).get j "decreases"),
    (← (vec Effect.wire).get j "effects"),
    (← (opt (vec (Stmt.wire depth))).get j "body"),
    (← (opt Intrinsic.wire).get j "intrinsic"),
    (← flag.defaulted j divergeKey false),
    (← Span.wire.get j "span")⟩
  emit := fun x => .obj (List.reduceOption [
    some ("body", (opt (vec (Stmt.wire depth))).emit x.body),
    if x.clearRegisters then some ("clear_registers", flag.emit x.clearRegisters) else none,
    if !x.contractCases.isEmpty then some ("contract_cases", (vec text).emit x.contractCases) else none,
    some ("decreases", (vec (Spec.wire depth)).emit x.decreases),
    some ("effects", (vec Effect.wire).emit x.effects),
    some ("ensures", (vec Clause.wire).emit x.ensures),
    if x.inlineAlways then some ("inline_always", flag.emit x.inlineAlways) else none,
    some ("intrinsic", (opt Intrinsic.wire).emit x.intrinsic),
    some ("locals", (vec LocalDecl.wire).emit x.locals),
    some ("name", QName.wire.emit x.name),
    some ("params", (vec Param.wire).emit x.params),
    if x.mayDiverge then some (divergeKey, flag.emit x.mayDiverge) else none,
    some ("public", flag.emit x.isPublic),
    some ("requires", (vec Clause.wire).emit x.requires),
    some ("ret", (Ty.wire depth).emit x.ret),
    some ("span", Span.wire.emit x.span),
    some ("test", flag.emit x.test),
    if x.traitContract.isSome then some ("trait_contract", (opt TraitContract.wire).emit x.traitContract) else none])

private def Program.wire : Wire Program where
  read := fun j => return ⟨
    (← text.get j "package"),
    (← (vec text).get j "files"),
    (← (vec TypeDef.wire).get j "types"),
    (← (vec ConstDef.wire).get j "consts"),
    (← (vec SpecFn.wire).get j "spec_fns"),
    (← (vec Lemma.wire).get j "lemmas"),
    (← (vec Func.wire).get j "fns"),
    (← (vec Example.wire).get j "examples"),
    (← (opt u32).get j "entry")⟩
  emit := fun x => .obj [
    ("consts", (vec ConstDef.wire).emit x.consts),
    ("entry", (opt u32).emit x.entry),
    ("examples", (vec Example.wire).emit x.examples),
    ("files", (vec text).emit x.files),
    ("fns", (vec Func.wire).emit x.fns),
    ("lemmas", (vec Lemma.wire).emit x.lemmas),
    ("package", text.emit x.package),
    ("spec_fns", (vec SpecFn.wire).emit x.specFns),
    ("types", (vec TypeDef.wire).emit x.types)]

-- Structural comparison is ordered and multiplicity-sensitive. In
-- particular a repeated key cannot be hidden behind an earlier lookup.
mutual
  private def same : J → J → Bool
    | .nil, .nil => true
    | .bool x, .bool y => x == y
    | .nat x, .nat y => x == y
    | .str x, .str y => x == y
    | .arr xs, .arr ys => sameItems xs ys
    | .obj xs, .obj ys => sameFields xs ys
    | _, _ => false

  private def sameItems : List J → List J → Bool
    | [], [] => true
    | x :: xs, y :: ys => same x y && sameItems xs ys
    | _, _ => false

  private def sameFields : List (String × J) → List (String × J) → Bool
    | [], [] => true
    | (k,x) :: xs, (l,y) :: ys => k == l && same x y && sameFields xs ys
    | _, _ => false
end

mutual
  private theorem same_iff (x y : J) : same x y = true ↔ x = y := by
    cases x <;> cases y <;> simp [same, sameItems_iff, sameFields_iff]

  private theorem sameItems_iff (xs ys : List J) : sameItems xs ys = true ↔ xs = ys := by
    cases xs <;> cases ys <;> simp [sameItems, same_iff, sameItems_iff]

  private theorem sameFields_iff (xs ys : List (String × J)) :
      sameFields xs ys = true ↔ xs = ys := by
    cases xs <;> cases ys <;> simp [sameFields]
    rename_i a _ b _
    cases a
    cases b
    simp [same_iff, sameFields_iff]
end

-- A successful local projection pins every serialized field. Unknown
-- keys, missing fields, noncanonical defaults and duplicate keys fail.
private def Wire.checked (w : Wire α) (j : J) : Option α := do
  let p ← w.read j
  if same (w.emit p) j then some p else none

private theorem Wire.pinned {w : Wire α} {j : J} {v : α} (h : w.checked j = some v) :
    w.emit v = j := by
  obtain ⟨p,_,h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · rename_i ok
    cases h
    exact (same_iff _ _).mp ok
  · contradiction

private def paramsOK (size : Nat) (ids : List Nat) : Bool :=
  decide ids.Nodup && ids.all fun i => i < size

def tablesOK (p : Program) : Bool :=
  p.entry.all (fun i => i < p.fns.length) &&
  p.examples.all (fun e => e.callee < p.fns.length) &&
  p.fns.all (fun f => paramsOK f.locals.length (f.params.map Param.localId)) &&
  p.specFns.all (fun f => paramsOK f.locals.length f.params) &&
  p.lemmas.all (fun f => paramsOK f.locals.length f.params)

def encode : Program → J := Program.wire.emit

def decode (j : J) : Option Program := do
  let p ← Program.wire.checked j
  if tablesOK p then some p else none

variable {j : J} {p : Program}

theorem decoded (h : decode j = some p) : encode p = j ∧ tablesOK p = true := by
  obtain ⟨q,seen,h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · rename_i ok
    cases h
    exact ⟨Wire.pinned seen,ok⟩
  · contradiction

theorem roundtrip (h : decode j = some p) : encode p = j := (decoded h).1

theorem pinned {j' : J} (h : decode j = some p) (k : decode j' = some p) :
    j = j' := (roundtrip h).symm.trans (roundtrip k)

theorem projected {raw : CoreBytes.Bytes} (h : CoreBytes.Projected raw decode p) :
    ∃ fuel, CoreBytes.encode fuel (encode p) = some raw := by
  obtain ⟨fuel,tree,bytes,seen⟩ := h
  exact ⟨fuel,by rw [roundtrip seen,bytes]⟩

/-- Other observers of the same released bytes, even at a different
    serialization depth, must agree on the complete tree they parsed. -/
theorem observe {raw : CoreBytes.Bytes} (h : CoreBytes.Projected raw decode p)
    {other : J → Option α} {q : α} (k : CoreBytes.Projected raw other q) :
    other (encode p) = some q := by
  obtain ⟨_,bytes⟩ := projected h
  obtain ⟨_,_,actual,seen⟩ := k
  rw [CoreBytes.encode_injective bytes actual]
  exact seen

def readType := (Ty.wire depth).checked
def readSpec := (Spec.wire depth).checked
def readStmt := (Stmt.wire depth).checked
def readFunc := Func.wire.checked
def Ty.json := (Ty.wire depth).emit
def Spec.json := (Spec.wire depth).emit
def Stmt.json := (Stmt.wire depth).emit
def Func.json := Func.wire.emit
def LocalDecl.json := LocalDecl.wire.emit

theorem type_pinned {a : Ty} (h : readType j = some a) : a.json = j := Wire.pinned h
theorem spec_pinned {a : Spec} (h : readSpec j = some a) : a.json = j := Wire.pinned h
theorem stmt_pinned {a : Stmt} (h : readStmt j = some a) : a.json = j := Wire.pinned h
theorem func_pinned {a : Func} (h : readFunc j = some a) : a.json = j := Wire.pinned h

def Parameters (size : Nat) (ids : List Nat) : Prop :=
  ids.Nodup ∧ ∀ i ∈ ids, i < size

structure Tables (p : Program) : Prop where
  entry : ∀ i, p.entry = some i → i < p.fns.length
  exampleFn : ∀ e ∈ p.examples, e.callee < p.fns.length
  executable : ∀ f ∈ p.fns, Parameters f.locals.length (f.params.map Param.localId)
  spec : ∀ f ∈ p.specFns, Parameters f.locals.length f.params
  lemmaFn : ∀ f ∈ p.lemmas, Parameters f.locals.length f.params

theorem tables (h : decode j = some p) : Tables p := by
  have ok := (decoded h).2
  simp only [tablesOK,paramsOK,Bool.and_eq_true,Option.all_eq_true,List.all_eq_true,
    decide_eq_true_eq] at ok
  exact ⟨ok.1.1.1.1,ok.1.1.1.2,ok.1.1.2,ok.1.2,ok.2⟩

theorem function_table (h : decode j = some p) :
    field j "fns" = some (.arr (p.fns.map Func.json)) := by
  rw [← roundtrip h]
  rfl

theorem local_table (f : Func) :
    field f.json "locals" = some (.arr (f.locals.map LocalDecl.json)) := by
  dsimp only [Func.json, Func.wire]
  cases f.clearRegisters <;> cases f.contractCases.isEmpty <;> cases f.inlineAlways <;> rfl

theorem parameter {i : Nat} {f : Func} (h : decode j = some p) (atFn : p.fns[i]? = some f)
    {a : Param} (arg : a ∈ f.params) :
    ∃ fs ls d,
      field j "fns" = some (.arr fs) ∧ fs[i]? = some f.json ∧
      field f.json "locals" = some (.arr ls) ∧ ls[a.localId]? = some d.json ∧
      f.locals[a.localId]? = some d := by
  have info := (tables h).executable f (List.mem_of_getElem? atFn)
  have bound := info.2 a.localId (List.mem_map.mpr ⟨a,arg,rfl⟩)
  refine ⟨_,_,f.locals[a.localId],function_table h,?_, local_table f,?_,
    List.getElem?_eq_getElem bound⟩
  · rw [List.getElem?_map,atFn]
    rfl
  · rw [List.getElem?_map,List.getElem?_eq_getElem bound]
    rfl

theorem statement {i : Nat} {f : Func} {ss : List Stmt} {stmt : Stmt}
    (body : f.body = some ss) (atSite : ss[i]? = some stmt) :
    ∃ rows, field f.json "body" = some (.arr rows) ∧ rows[i]? = some stmt.json := by
  refine ⟨ss.map Stmt.json,?_,?_⟩
  · dsimp only [Func.json,Func.wire]
    rw [body]
    rfl
  · rw [List.getElem?_map,atSite]
    rfl

def Clause.json := Clause.wire.emit

theorem clause (c : Clause) : field c.json "prop" = some c.prop.json := by rfl

theorem signature (f : Func) :
    field f.json "requires" = some (.arr (f.requires.map Clause.json)) ∧
    field f.json "ensures" = some (.arr (f.ensures.map Clause.json)) ∧
    field f.json "ret" = some f.ret.json := by
  dsimp only [Func.json, Func.wire]
  cases f.clearRegisters <;> cases a : f.contractCases.isEmpty <;> cases b : f.inlineAlways <;>
    cases c : f.mayDiverge <;> exact ⟨rfl,rfl,rfl⟩

namespace Controls

private def origin : J := .obj [("file",.nat 2), ("hi",.nat 11), ("lo",.nat 3)]
private def machine : J := .obj [("Int",.str "I128")]
private def lit (s : String) : J :=
  .obj [("kind",.obj [("Int",.str s)]), ("span",origin), ("ty",machine)]

example : readType (.obj [("MathMap",.arr [machine,.obj [("MathSet",.str "Bool")]])]) =
    some (.MathMap (.Int .I128) (.MathSet .Bool)) := by core_refl
example : readType (.obj [("Array",.arr [machine,.nat (2^32)])]) = none := by core_refl
example : readType (.obj [("Vec",machine),("Vec",machine)]) = none := by core_refl
example : readType (.obj [("Int",.str "I256")]) = none := by core_refl
example : readSpec (lit "-12") = some ⟨.Int "-12",.Int .I128,⟨2,3,11⟩⟩ := by core_refl
example : readSpec (lit "-0") = none := by core_refl
example : readSpec (lit "02") = none := by core_refl

private def variant (args : List J) : J := .obj [
  ("kind",.obj [("Variant",.arr ([.nat 0,.nat 1] ++ args))]),
  ("span",origin), ("ty",.obj [("Enum",.nat 0)])]

-- The empty payload has only the two-element encoding.
example : readSpec (variant []) = some ⟨.Variant 0 1 [],.Enum 0,⟨2,3,11⟩⟩ := by core_refl
example : readSpec (variant [.arr []]) = none := by core_refl
example : readSpec (variant [.arr [lit "2"]]) =
    some ⟨.Variant 0 1 [⟨.Int "2",.Int .I128,⟨2,3,11⟩⟩],.Enum 0,⟨2,3,11⟩⟩ := by core_refl

private def nested (extras : List (String × J)) : J := .obj [
  ("kind",.obj [("Drop",.obj [("place",.obj
    ([("local",.nat 1),("proj",.arr [.obj [("Field",.nat 0)]])] ++ extras))])]),
  ("site",.nat 3),("span",origin)]

example : readStmt (nested []) = some ⟨.Drop ⟨1,[.Field 0]⟩,3,⟨2,3,11⟩⟩ := by core_refl
example : readStmt (nested [("unknown",.nil)]) = none := by core_refl
example : readStmt (nested [("local",.nat 1)]) = none := by core_refl

-- Arbitrary-precision integers are outside this syntax and the word model.
-- Each refusal is paired with the machine form in the same position.
private def bits (kind : J) : J :=
  .obj [("kind",kind), ("span",origin), ("ty",machine)]
private def operands : J := .arr [lit "6", lit "3"]

example : readType (.str "MathInt") = some .MathInt := by core_refl
example : readType (.str "BigInt") = none := by core_refl
example : readType (.str "BigUint") = none := by core_refl
example : readType (.obj [("Vec",.str "BigInt")]) = none := by core_refl
example : (readSpec (bits (.obj [("Machine",.arr [.str "BitAnd",.str "I128",operands])]))).isSome =
    true := by core_refl
example : readSpec (bits (.obj [("BigBits",.arr [.str "BitAnd",operands])])) = none := by core_refl

private def func : Func where
  name := ⟨"pkg","test"⟩
  isPublic := true
  test := false
  inlineAlways := true
  clearRegisters := false
  contractCases := ["ok"]
  params := [⟨0,.RefMut⟩]
  ret := .Unit
  locals := [⟨.Source "xs" 0,.Vec (.Int .U8),false,false,⟨0,2,3⟩⟩]
  requires := []
  ensures := []
  traitContract := some ⟨[],[]⟩
  decreases := []
  effects := [.Alloc]
  body := some [⟨.Return none,0,⟨0,1,2⟩⟩]
  intrinsic := none
  mayDiverge := true
  span := ⟨0,1,2⟩

private def library (f : Func) : Program :=
  ⟨"pkg",["file"],[],[],[],[],[f],[],none⟩

example : decode (encode (library func)) = some (library func) := by core_refl
example : decode (encode (library {func with inlineAlways := false, clearRegisters := true})) =
    some (library {func with inlineAlways := false, clearRegisters := true}) := by core_refl
example : field func.json "clear_registers" = none := by core_refl
example : field ({func with clearRegisters := true} : Func).json "clear_registers" =
    some (.bool true) := by core_refl
example : decode (encode {library func with entry := some 1}) = none := by core_refl
example : decode (encode (library {func with locals := []})) = none := by core_refl
example : decode (encode (library {func with params := func.params ++ func.params})) =
    none := by core_refl

private def put (key : String) (value : J) : J → J
  | .obj xs => .obj (xs.map fun (k,x) => (k, if k == key then value else x))
  | j => j

/-- The library above with one field of its function replaced. -/
private def edited (key : String) (value : J) : Option Program :=
  decode (put "fns" (.arr [put key value func.json]) (encode (library func)))

private def returned (c : J) : J := .arr [.obj [
  ("kind",.obj [("Return",.obj [("value",.obj [("Const",c)])])]), ("site",.nat 0), ("span",origin)]]

-- One arbitrary-precision type, constant or output record refuses the program.
example : (edited "ret" machine).isSome = true := by core_refl
example : edited "ret" (.str "BigInt") = none := by core_refl
example : edited "ret" (.str "BigUint") = none := by core_refl
example : (edited "body" (returned (.obj [("Int",
    .obj [("ty",.str "I128"),("value",.str "3")])]))).isSome = true := by core_refl
example : edited "body" (returned (.obj [("BigInt",
    .obj [("unsigned",.bool false),("value",.str "3")])])) = none := by core_refl
example : (edited "intrinsic" (.str "PrintInt")).isSome = true := by core_refl
example : edited "intrinsic" (.str "PrintBigInt") = none := by core_refl
example : edited "intrinsic" (.str "PrintBigUint") = none := by core_refl

end Controls

end Makoto.S1.Schema
