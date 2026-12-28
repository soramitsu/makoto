import HostSignatures
import HostBuffers

/-! Dispatch of Core host tags under rules version 2. The observable
    argument tuple and the window arguments are supplied by the caller.
    This module does not extract them from the executable store. -/
namespace Makoto.S1.HostDispatch
set_option autoImplicit false

def record : Schema.HostOp → Host.Record
  | .Arg => .arg
  | .Open => .openFile
  | .Read => .read
  | .ReadAt => .readAt
  | .Write => .write
  | .Sync => .sync
  | .Close => .close
  | .Temporary => .temporary
  | .Mkdir => .mkdir
  | .Link => .link
  | .Unlink => .unlink
  | .DirNext => .dirNext
  | .Sleep => .sleep
  | .SteadyMs => .steadyMs
  | .UnixSeconds => .unixSeconds
  | .Wipe => .wipe
  | .Random => .random
  | .Connect => .connect
  | .TlsVerified => .tlsVerified
  | .TlsConnect => .tlsConnect
  | .TlsPeerDer => .tlsPeerDer
  | .X25519Public => .x25519Public
  | .X25519Shared => .x25519Shared
  | .MlKem768Public => .mlKem768Public
  | .MlKem768Decap => .mlKem768Decap
  | .MlDsa65Verify => .mlDsa65Verify
  | .ChachaSeal => .chachaSeal
  | .ChachaOpen => .chachaOpen
  | .Argon2id => .argon2id
  | .BlsSign => .blsSign
  | .FileSnapshot => .fileSnapshot
  | .EnvGet => .envGet
  | .UnixMs => .unixMs
  | .SleepUntil => .sleepUntil
  | .Listen => .listen
  | .LocalPort => .localPort
  | .Accept => .accept
  | .Recv => .recv
  | .Send => .send
  | .Shutdown => .shutdown
  | .NetClose => .netClose
  | .TlsClient => .tlsClient
  | .TlsAlpn => .tlsAlpn
  | .TlsServer => .tlsServer
  | .HardenProcess => .hardenProcess
  | .FileStat => .fileStat
  | .TlsServerNoClientAuth => .tlsServerNoClientAuth
  | .TcpNodelay => .tcpNodelay
  | .UnixConnect => .unixConnect
  | .PathStat => .pathStat
  | .SignalWait => .signalWait
  | .SteadyNs => .steadyNs

def schema : Host.Record → Schema.HostOp
  | .arg => .Arg
  | .openFile => .Open
  | .read => .Read
  | .readAt => .ReadAt
  | .write => .Write
  | .sync => .Sync
  | .close => .Close
  | .temporary => .Temporary
  | .mkdir => .Mkdir
  | .link => .Link
  | .unlink => .Unlink
  | .dirNext => .DirNext
  | .sleep => .Sleep
  | .steadyMs => .SteadyMs
  | .unixSeconds => .UnixSeconds
  | .wipe => .Wipe
  | .random => .Random
  | .connect => .Connect
  | .tlsVerified => .TlsVerified
  | .tlsConnect => .TlsConnect
  | .tlsPeerDer => .TlsPeerDer
  | .x25519Public => .X25519Public
  | .x25519Shared => .X25519Shared
  | .mlKem768Public => .MlKem768Public
  | .mlKem768Decap => .MlKem768Decap
  | .mlDsa65Verify => .MlDsa65Verify
  | .chachaSeal => .ChachaSeal
  | .chachaOpen => .ChachaOpen
  | .argon2id => .Argon2id
  | .blsSign => .BlsSign
  | .fileSnapshot => .FileSnapshot
  | .envGet => .EnvGet
  | .unixMs => .UnixMs
  | .sleepUntil => .SleepUntil
  | .listen => .Listen
  | .localPort => .LocalPort
  | .accept => .Accept
  | .recv => .Recv
  | .send => .Send
  | .shutdown => .Shutdown
  | .netClose => .NetClose
  | .tlsClient => .TlsClient
  | .tlsAlpn => .TlsAlpn
  | .tlsServer => .TlsServer
  | .hardenProcess => .HardenProcess
  | .fileStat => .FileStat
  | .tlsServerNoClientAuth => .TlsServerNoClientAuth
  | .tcpNodelay => .TcpNodelay
  | .unixConnect => .UnixConnect
  | .pathStat => .PathStat
  | .signalWait => .SignalWait
  | .steadyNs => .SteadyNs

@[simp] theorem schemaRecord (op : Schema.HostOp) : schema (record op) = op := by
  cases op <;> rfl

@[simp] theorem recordSchema (r : Host.Record) : record (schema r) = r := by
  cases r <;> rfl

theorem distinct {a b : Schema.HostOp} : record a = record b ↔ a = b :=
  ⟨fun h => by simpa using congrArg schema h,congrArg record⟩

theorem sameIndex (op : Schema.HostOp) : (record op).ctorIdx = op.ctorIdx := by
  cases op <;> rfl

/-- The result and effects in makoto-core/src/host.rs. The effect table is
    for version 2 only. Pure operations leave the history unchanged. -/
def result (_ : Schema.HostOp) : Schema.Ty := .Int .I64

def effect : Schema.HostOp → Option Schema.Effect
  | .Arg | .EnvGet | .HardenProcess | .SignalWait => some .Env
  | .Open | .ReadAt | .Read | .Write | .Sync | .Close | .Mkdir | .Unlink | .Link | .FileSnapshot
  | .DirNext | .Temporary | .FileStat | .PathStat => some .Fs
  | .SteadyMs | .SteadyNs | .UnixSeconds | .UnixMs | .Sleep | .SleepUntil => some .Time
  | .Random => some .Rand
  | .Connect | .TlsConnect | .TlsVerified | .TlsPeerDer | .Listen | .LocalPort | .Accept | .Recv
  | .Send | .Shutdown | .NetClose | .TlsClient | .TlsAlpn | .TlsServer | .TlsServerNoClientAuth
  | .TcpNodelay | .UnixConnect => some .Net
  | .Wipe | .X25519Public | .X25519Shared | .MlKem768Public | .MlKem768Decap | .MlDsa65Verify
  | .ChachaSeal | .ChachaOpen | .Argon2id | .BlsSign => none

def effects (op : Schema.HostOp) : List Schema.Effect := (effect op).toList

def lower : Schema.Effect → Effect
  | .Io => .io
  | .Alloc => .alloc
  | .Fs => .fs
  | .Net => .net
  | .Time => .time
  | .Rand => .rand
  | .Env => .env
  | .Thread => .thread

/-- A direct table indexed by the Core tags, so checking the operation
    correspondence includes the status and the kind of write window. -/
def response : Schema.HostOp → Host.Range × Host.Window
  | .Arg | .DirNext => (.length,.all)
  | .EnvGet => (.nonnegative,.all)
  | .HardenProcess | .Sync | .Close | .Mkdir | .Link | .Unlink | .Sleep | .SleepUntil
  | .Shutdown | .NetClose | .TlsConnect | .TlsVerified | .TlsClient | .TlsServer
  | .TlsServerNoClientAuth | .TcpNodelay => (.zero,.absent)
  | .SignalWait => (.signal,.absent)
  | .Open | .Temporary | .Connect | .Listen | .Accept | .UnixConnect => (.positive,.absent)
  | .Read | .ReadAt | .Recv => (.count,.offset)
  | .Write | .Send => (.count,.absent)
  | .FileSnapshot => (.fixed 64,.all)
  | .FileStat | .PathStat => (.fixed 64,.stat)
  | .SteadyMs | .SteadyNs => (.nonnegative,.absent)
  | .UnixMs | .UnixSeconds => (.any,.absent)
  | .Random => (.zero,.count)
  | .LocalPort => (.port,.absent)
  | .TlsPeerDer => (.der,.all)
  | .TlsAlpn => (.alpn,.all)
  | .MlDsa65Verify => (.verify,.absent)
  | .Wipe => (.zero,.wipe)
  | .X25519Public | .X25519Shared | .MlKem768Decap | .Argon2id => (.fixed 32,.fixed 32)
  | .MlKem768Public => (.fixed 1184,.fixed 1184)
  | .BlsSign => (.fixed 96,.fixed 96)
  | .ChachaSeal => (.seal,.seal)
  | .ChachaOpen => (.decrypt,.decrypt)

def shape (op : Schema.HostOp) : Host.Shape :=
  ⟨(effect op).map lower,(response op).1,(response op).2⟩

theorem shapeRecord (op : Schema.HostOp) : Host.shape (record op) = shape op := by
  cases op <;> rfl

theorem effectRecord (op : Schema.HostOp) :
    (Host.shape (record op)).effect = (effect op).map lower := by
  rw [shapeRecord]
  rfl

/-- Check precisely the bodyless intrinsic tag, signed result and exact
    effect list. The parameter and contract checks are separate. -/
def metadata (f : Schema.Func) : Option Schema.HostOp :=
  match f.intrinsic,f.body,f.ret with
  | some (.Host op),none,.Int .I64 => if f.effects = effects op then some op else none
  | _,_,_ => none

theorem metadataIff {f : Schema.Func} {op : Schema.HostOp} :
    metadata f = some op ↔ f.intrinsic = some (.Host op) ∧ f.body = none ∧
      f.ret = result op ∧ f.effects = effects op := by
  constructor
  · unfold metadata
    split
    case h_2 => intro impossible; cases impossible
    split <;> intro h
    · cases h
      exact ⟨by assumption,by assumption,by assumption,by assumption⟩
    · contradiction
  · rintro ⟨intr,body,ret,fx⟩
    simp [metadata,intr,body,ret,result,fx]

/-- The full signature check supplies the tag and effect required by the host model. -/
theorem acceptsMetadata {f : Schema.Func} {op : Schema.HostOp}
    (ok : HostSignatures.accepts op f = true) : metadata f = some op := by
  obtain ⟨tag,body⟩ := HostSignatures.bodyless ok
  obtain ⟨_,fx,ret,_⟩ := HostSignatures.exactSignature ok
  have eq : HostSignatures.effects op = effects op := by cases op <;> rfl
  exact metadataIff.mpr ⟨tag,body,ret,fx.trans eq⟩

variable {X : Type} {op : Schema.HostOp} {start n : Nat} {inputs : X}
  {obs : Host.Observe X} {s t : Host.State} {w u : Effects.World}

def call (op : Schema.HostOp) (start n : Nat) (inputs : X) : Host.Call X :=
  ⟨record op,start,n,inputs⟩

/-- Every successful transition includes an i64 return slot. Its value
    can be a negative error status. -/
def Outcome (obs : Host.Observe X) (op : Schema.HostOp) (start n : Nat) (inputs : X)
    (s t : Host.State) : Prop :=
  ∃ written : List Int, HostBuffers.Facts obs (call op start n inputs)
    (HostBuffers.integers s.buf) (HostBuffers.integers t.buf) written t.status

theorem exactOutcome :
    (Host.operation obs (call op start n inputs)).run s (.ok t) ↔ Outcome obs op start n inputs s t :=
  HostBuffers.exactOutcome

theorem signed (h : Outcome obs op start n inputs s t) :
    result op = .Int .I64 ∧ -9223372036854775808 ≤ t.status ∧ t.status ≤ 9223372036854775807 := by
  obtain ⟨_,facts⟩ := h
  exact ⟨rfl,facts.signed⟩

def charged (op : Schema.HostOp) (w : Effects.World) : Effects.World :=
  {w with history := w.history ++ (effects op).map lower}

theorem chargeRecord (op : Schema.HostOp) (w : Effects.World) :
    Host.charge (record op) w = charged op w := by
  unfold Host.charge charged effects
  rw [effectRecord]
  cases effect op <;> simp [Effects.World.step,Effects.Event.kind]

/-- In the session semantics an error reply also incurs the declared
    charge. No other part of the effects world changes. -/
theorem exactInvocation :
    (Host.invoke obs (call op start n inputs)).run (s,w) (.ok (t,u)) ↔
      Outcome obs op start n inputs s t ∧ u = charged op w := by
  rw [← exactOutcome,← chargeRecord]
  simp only [Host.invoke,Host.operation,call,Except.ok.injEq,Prod.mk.injEq]
  grind

/-- Connect the result and charge of an invocation directly to checked
    fields of the declaration. The argument adapter is still a premise. -/
theorem declared {f : Schema.Func} (checked : HostSignatures.accepts op f = true)
    (ran : (Host.invoke obs (call op start n inputs)).run (s,w) (.ok (t,u))) :
    f.intrinsic = some (.Host op) ∧ f.body = none ∧ f.ret = .Int .I64 ∧
    (-9223372036854775808 ≤ t.status ∧ t.status ≤ 9223372036854775807) ∧
    u = {w with history := w.history ++ f.effects.map lower} ∧ Outcome obs op start n inputs s t := by
  obtain ⟨intr,body,ret,fx⟩ := metadataIff.mp (acceptsMetadata checked)
  obtain ⟨facts,charge⟩ := exactInvocation.mp ran
  exact ⟨intr,body,ret,(signed facts).2,by rw [fx]; exact charge,facts⟩

theorem effectCheck {V : Type} (obs : Host.Observe X) (op : Schema.HostOp)
    (start n : Nat) (inputs : X) (policy : Effects.Policy) (site : Nat)
    (allowed : ∀ e ∈ effects op, policy.allows site (lower e)) :
    Effects.check (Host.view (call op start n inputs)) policy site
      (.act (Host.invoke obs (call op start n inputs)) : Code Host.Session V) := by
  apply Host.effect_check
  intro e granted
  simp only [call,effectRecord,Option.map_eq_some_iff] at granted
  obtain ⟨kind,eq,rfl⟩ := granted
  exact allowed kind (by simp [effects,eq])

#print axioms schemaRecord
#print axioms recordSchema
#print axioms distinct
#print axioms sameIndex
#print axioms shapeRecord
#print axioms metadataIff
#print axioms exactOutcome
#print axioms signed
#print axioms exactInvocation
#print axioms declared
#print axioms effectCheck
end Makoto.S1.HostDispatch
