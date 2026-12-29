import SchemaSyntax

/-! The 0.2 host operation signatures observed by production.rs from HostOp::ALL.
    This checks the decoded interface. The meaning and exact contents of each
    postcondition, and the ordering and use of records in a package, are separate
    checks. A 0.1 host record with the blanket Io effect is outside this table. -/
namespace Makoto.S1.HostSignatures
open Schema
set_option autoImplicit false

private structure Signature where
  name : String
  params : List (ParamMode × Ty)
  effects : List Effect

private def val (ty : IntTy) : ParamMode × Ty := (.Value,.Int ty)
private def bytes : ParamMode × Ty := (.Ref,.Slice (.Int .U8))
private def buffer : ParamMode × Ty := (.RefMut,.Slice (.Int .U8))

private def table : HostOp → Signature
  | .Arg => ⟨"os_arg", [val .Usize, buffer], [.Env]⟩
  | .Open => ⟨"os_open", [bytes, val .Usize, val .U8], [.Fs]⟩
  | .Read => ⟨"os_read", [val .I64, buffer, val .Usize, val .Usize], [.Fs]⟩
  | .ReadAt => ⟨"os_read_at", [val .I64, buffer, val .Usize, val .Usize, val .Usize], [.Fs]⟩
  | .Write => ⟨"os_write", [val .I64, bytes, val .Usize, val .Usize], [.Fs]⟩
  | .Sync => ⟨"os_sync", [val .I64], [.Fs]⟩
  | .Close => ⟨"os_close", [val .I64], [.Fs]⟩
  | .Temporary => ⟨"os_tempfile", [], [.Fs]⟩
  | .Mkdir => ⟨"os_mkdir", [bytes, val .Usize], [.Fs]⟩
  | .Link => ⟨"os_link", [bytes, val .Usize, bytes, val .Usize], [.Fs]⟩
  | .Unlink => ⟨"os_unlink", [bytes, val .Usize], [.Fs]⟩
  | .DirNext => ⟨"os_dir_next", [val .I64, buffer], [.Fs]⟩
  | .Sleep => ⟨"os_sleep_ms", [val .U32], [.Time]⟩
  | .SteadyMs => ⟨"os_steady_ms", [], [.Time]⟩
  | .UnixSeconds => ⟨"os_unix_seconds", [], [.Time]⟩
  | .Wipe => ⟨"os_wipe", [buffer], []⟩
  | .Random => ⟨"os_random", [buffer, val .Usize], [.Rand]⟩
  | .Connect => ⟨"os_connect", [bytes, val .Usize, val .U16, val .U32], [.Net]⟩
  | .TlsVerified => ⟨"os_tls_verified", [val .I64, bytes, val .Usize, bytes, val .Usize], [.Net]⟩
  | .TlsConnect => ⟨"os_tls_connect", [val .I64, bytes, val .Usize, bytes, val .Usize], [.Net]⟩
  | .TlsPeerDer => ⟨"os_tls_peer_der", [val .I64, buffer], [.Net]⟩
  | .X25519Public => ⟨"os_x25519_public", [bytes, buffer], []⟩
  | .X25519Shared => ⟨"os_x25519_shared", [bytes, bytes, buffer], []⟩
  | .MlKem768Public => ⟨"os_mlkem768_public", [bytes, buffer], []⟩
  | .MlKem768Decap => ⟨"os_mlkem768_decap", [bytes, bytes, buffer], []⟩
  | .MlDsa65Verify => ⟨"os_mldsa65_verify", [bytes, bytes, bytes, bytes, val .Usize], []⟩
  | .ChachaSeal => ⟨"os_chacha_seal", [bytes, bytes, bytes, val .Usize, bytes, val .Usize, buffer], []⟩
  | .ChachaOpen => ⟨"os_chacha_open", [bytes, bytes, bytes, val .Usize, bytes, val .Usize, buffer], []⟩
  | .Argon2id => ⟨"os_argon2id", [bytes, val .Usize, bytes, val .U32, val .U32, val .U32, buffer], []⟩
  | .BlsSign => ⟨"os_bls_sign", [bytes, bytes, val .Usize, bytes, bytes, buffer], []⟩
  | .FileSnapshot => ⟨"os_file_snapshot", [val .I64, buffer], [.Fs]⟩
  | .EnvGet => ⟨"os_env_get", [bytes, buffer], [.Env]⟩
  | .UnixMs => ⟨"os_unix_ms", [], [.Time]⟩
  | .SleepUntil => ⟨"os_sleep_until", [val .U64], [.Time]⟩
  | .Listen => ⟨"os_listen", [bytes, val .Usize, val .U16, val .U32], [.Net]⟩
  | .LocalPort => ⟨"os_local_port", [val .I64], [.Net]⟩
  | .Accept => ⟨"os_accept", [val .I64, val .U64], [.Net]⟩
  | .Recv => ⟨"os_recv", [val .I64, buffer, val .Usize, val .Usize, val .U64], [.Net]⟩
  | .Send => ⟨"os_send", [val .I64, bytes, val .Usize, val .Usize, val .U64], [.Net]⟩
  | .Shutdown => ⟨"os_shutdown", [val .I64, val .U8], [.Net]⟩
  | .NetClose => ⟨"os_net_close", [val .I64], [.Net]⟩
  | .TlsClient => ⟨"os_tls_client", [val .I64, bytes, val .Usize, bytes, bytes, bytes, bytes, val .U64], [.Net]⟩
  | .TlsAlpn => ⟨"os_tls_alpn", [val .I64, buffer], [.Net]⟩
  | .TlsServer => ⟨"os_tls_server", [val .I64, bytes, bytes, bytes, bytes, val .U64], [.Net]⟩
  | .HardenProcess => ⟨"os_harden_process", [], [.Env]⟩
  | .FileStat => ⟨"os_file_stat", [val .I64, buffer], [.Fs]⟩
  | .TlsServerNoClientAuth => ⟨"os_tls_server_no_client_auth", [val .I64, bytes, bytes, bytes, val .U64], [.Net]⟩
  | .TcpNodelay => ⟨"os_tcp_nodelay", [val .I64, val .U8], [.Net]⟩
  | .UnixConnect => ⟨"os_unix_connect", [bytes, val .Usize, val .U32], [.Net]⟩
  | .PathStat => ⟨"os_path_stat", [bytes, val .Usize, buffer], [.Fs]⟩
  | .SignalWait => ⟨"os_signal_wait", [val .U32], [.Env]⟩
  | .SteadyNs => ⟨"os_steady_ns", [], [.Time]⟩

def name (op : HostOp) : String := (table op).name
def params (op : HostOp) : List (ParamMode × Ty) := (table op).params
def effects (op : HostOp) : List Effect := (table op).effects
def result (_op : HostOp) : Ty := .Int .I64

/-- Only integers and byte slices occur in the host table. -/
private def hostTy : Ty → Ty → Bool
  | .Int x,.Int y => x == y
  | .Slice (.Int .U8),.Slice (.Int .U8) => true
  | _,_ => false

private theorem hostTyEq {x y : Ty} (ok : hostTy x y = true) : x = y := by
  unfold hostTy at ok
  split at ok <;> simp_all

/-- Span::is_dummy tests the file number. Parameter names may vary, but
    each must be a different Source identifier at shadow zero. -/
private def slots : Nat → List String → List Param → List LocalDecl → List (ParamMode × Ty) → Bool
  | _,_,[],[],[] => true
  | i,seen,q::qs,d::ds,(m,t)::ts =>
    match d.origin with
    | .Source n 0 =>
      !seen.contains n && !d.ghost && !d.isMutable && d.span.file == 4294967295 &&
      q.localId == i && q.mode == m && hostTy d.ty t && slots (i+1) (n::seen) qs ds ts
    | _ => false
  | _,_,_,_,_ => false

private def header (op : HostOp) (f : Func) : Bool :=
  (match f.intrinsic with | some (.Host actual) => actual == op | _ => false) &&
  f.name.modName == "@builtin" && f.isPublic && !f.test && !f.inlineAlways &&
  !f.clearRegisters && !f.mayDiverge && f.body.isNone && f.span.file == 4294967295 &&
  f.contractCases.isEmpty && f.traitContract.isNone && f.decreases.isEmpty &&
  f.requires.isEmpty && f.ensures.all fun c => c.origin == .Intrinsic

def accepts (op : HostOp) (f : Func) : Bool :=
  header op f && f.name.name == name op && f.effects == effects op &&
  hostTy f.ret (result op) && slots 0 [] f.params f.locals (params op)

private theorem slotsExact {i : Nat} {seen : List String} {qs : List Param} {ds : List LocalDecl}
    {ts : List (ParamMode × Ty)} (ok : slots i seen qs ds ts = true) :
    qs.map Param.localId = List.range' i ts.length ∧ qs.map Param.mode = ts.map Prod.fst ∧
    ds.map LocalDecl.ty = ts.map Prod.snd := by
  induction ts generalizing i seen qs ds with
  | nil => cases qs <;> cases ds <;> simp [slots] at *
  | cons a ts ih =>
    obtain ⟨m,t⟩ := a
    cases qs <;> cases ds <;> simp only [slots,Bool.false_eq_true] at ok
    all_goals try contradiction
    split at ok
    · simp only [Bool.and_eq_true,beq_iff_eq] at ok
      obtain ⟨⟨⟨⟨_,idx⟩,mode⟩,ty⟩,rest⟩ := ok
      obtain ⟨ids,modes,types⟩ := ih rest
      simp [List.range',idx,mode,hostTyEq ty,ids,modes,types]
    · contradiction

theorem exactSignature {op : HostOp} {f : Func} (ok : accepts op f = true) :
    f.name.name = name op ∧ f.effects = effects op ∧ f.ret = result op ∧
    f.params.map Param.localId = List.range' 0 (params op).length ∧
    f.params.map Param.mode = (params op).map Prod.fst ∧
    f.locals.map LocalDecl.ty = (params op).map Prod.snd := by
  simp only [accepts,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨_,n⟩,e⟩,r⟩,s⟩ := ok
  exact ⟨n,e,hostTyEq r,slotsExact s⟩

theorem bodyless {op : HostOp} {f : Func} (ok : accepts op f = true) :
    f.intrinsic = some (.Host op) ∧ f.body = none := by
  simp only [accepts,header,Bool.and_eq_true,and_assoc] at ok
  obtain ⟨tag,_,_,_,_,_,_,absent,_⟩ := ok
  refine ⟨?_,Option.isNone_iff_eq_none.mp absent⟩
  split at tag
  · rename_i actual eq
    rw [eq,beq_iff_eq.mp tag]
  · contradiction

#print axioms bodyless
#print axioms exactSignature
end Makoto.S1.HostSignatures
