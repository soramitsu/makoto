//! Checked native host calls. Reference parameters carry a bounded byte slice.
use crate::{Effect, IntTy, ParamMode, Ty};
use serde::{Deserialize, Serialize};

#[derive(Clone, Copy)]
pub enum HostParam {
    Byte,
    Port,
    U32,
    Word,
    Handle,
    Bytes,
    Buffer,
    /// [0.2] A `u64` by value: the absolute `os_steady_ms` deadline of the blocking `net`
    /// and `time` operations (`u64::MAX` means none), or a task id.
    U64,
}

impl HostParam {
    pub fn formal(self) -> (ParamMode, Ty) {
        use HostParam::*;
        match self {
            Bytes | Buffer => (
                if matches!(self, Bytes) {
                    ParamMode::Ref
                } else {
                    ParamMode::RefMut
                },
                Ty::Slice(Box::new(Ty::Int(IntTy::U8))),
            ),
            _ => (
                ParamMode::Value,
                Ty::Int(match self {
                    Byte => IntTy::U8,
                    Port => IntTy::U16,
                    U32 => IntTy::U32,
                    Word => IntTy::Usize,
                    Handle => IntTy::I64,
                    U64 => IntTy::U64,
                    Bytes | Buffer => unreachable!(),
                }),
            ),
        }
    }
}

macro_rules! host_calls {
    ($( $(#[$m:meta])* $id:ident => $name:literal ($($p:ident),*); )+) => {
        #[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
        pub enum HostOp { $( $(#[$m])* $id, )+ }
        impl HostOp {
            /// Every host operation, in declaration order.
            pub const ALL: &'static [HostOp] = &[ $( Self::$id, )+ ];
            /// The 0.1 host operation with this source name. The 0.2 operations are not found,
            /// so name resolution and the host-needs inventory of the 0.1 toolchain are
            /// unchanged; see [`HostOp::named_02`].
            pub fn named(name: &str) -> Option<Self> {
                Self::named_02(name).filter(|op| !op.is_02())
            }
            /// [0.2] The host operation with this source name, the 0.2 operations included.
            pub fn named_02(name: &str) -> Option<Self> {
                match name { $( $name => Some(Self::$id), )+ _ => None }
            }
            pub fn name(self) -> &'static str {
                match self { $( Self::$id => $name, )+ }
            }
            pub fn params(self) -> &'static [HostParam] {
                use HostParam::*;
                match self { $( Self::$id => &[$($p),*], )+ }
            }
        }
    };
}
host_calls! {
    Arg => "os_arg"(Word,Buffer);
    Open => "os_open"(Bytes,Word,Byte);
    Read => "os_read"(Handle,Buffer,Word,Word);
    ReadAt => "os_read_at"(Handle,Buffer,Word,Word,Word);
    Write => "os_write"(Handle,Bytes,Word,Word);
    Sync => "os_sync"(Handle);
    Close => "os_close"(Handle);
    Temporary => "os_tempfile"();
    Mkdir => "os_mkdir"(Bytes,Word);
    Link => "os_link"(Bytes,Word,Bytes,Word);
    Unlink => "os_unlink"(Bytes,Word);
    DirNext => "os_dir_next"(Handle,Buffer);
    Sleep => "os_sleep_ms"(U32);
    SteadyMs => "os_steady_ms"();
    UnixSeconds => "os_unix_seconds"();
    Wipe => "os_wipe"(Buffer);
    Random => "os_random"(Buffer,Word);
    Connect => "os_connect"(Bytes,Word,Port,U32);
    TlsVerified => "os_tls_verified"(Handle,Bytes,Word,Bytes,Word);
    TlsConnect => "os_tls_connect"(Handle,Bytes,Word,Bytes,Word);
    TlsPeerDer => "os_tls_peer_der"(Handle,Buffer);
    X25519Public => "os_x25519_public"(Bytes,Buffer);
    X25519Shared => "os_x25519_shared"(Bytes,Bytes,Buffer);
    MlKem768Public => "os_mlkem768_public"(Bytes,Buffer);
    MlKem768Decap => "os_mlkem768_decap"(Bytes,Bytes,Buffer);
    MlDsa65Verify => "os_mldsa65_verify"(Bytes,Bytes,Bytes,Bytes,Word);
    ChachaSeal => "os_chacha_seal"(Bytes,Bytes,Bytes,Word,Bytes,Word,Buffer);
    ChachaOpen => "os_chacha_open"(Bytes,Bytes,Bytes,Word,Bytes,Word,Buffer);
    Argon2id => "os_argon2id"(Bytes,Word,Bytes,U32,U32,U32,Buffer);
    BlsSign => "os_bls_sign"(Bytes,Bytes,Word,Bytes,Bytes,Buffer);
    FileSnapshot => "os_file_snapshot"(Handle,Buffer);
    /// [0.2] `os_env_get(name: &[u8], out: &mut [u8]) -> i64`: the value's full length, with
    /// `min(result, out.len())` bytes written; `-ENOENT` when unset (`env`).
    EnvGet => "os_env_get"(Bytes,Buffer);
    /// [0.2] `os_unix_ms() -> i64` (`time`).
    UnixMs => "os_unix_ms"();
    /// [0.2] `os_sleep_until(deadline_ms: u64) -> i64` (`time`).
    SleepUntil => "os_sleep_until"(U64);
    /// [0.2] `os_listen(host: &[u8], n: usize, port: u16, backlog: u32)`: a listener handle
    /// bound with `SO_REUSEADDR`; port 0 picks a free port (`net`).
    Listen => "os_listen"(Bytes,Word,Port,U32);
    /// [0.2] `os_local_port(handle)`: the bound port (`net`).
    LocalPort => "os_local_port"(Handle);
    /// [0.2] `os_accept(listener, deadline_ms: u64)`: a connected stream handle (`net`).
    Accept => "os_accept"(Handle,U64);
    /// [0.2] `os_recv(handle, out: &mut [u8], start: usize, n: usize, deadline_ms: u64)`:
    /// bytes received into `out[start..start+n]`; 0 at end of stream (`net`).
    Recv => "os_recv"(Handle,Buffer,Word,Word,U64);
    /// [0.2] `os_send(handle, bytes: &[u8], start: usize, n: usize, deadline_ms: u64)`: bytes
    /// sent from `bytes[start..start+n]`, at least 1 (`net`).
    Send => "os_send"(Handle,Bytes,Word,Word,U64);
    /// [0.2] `os_shutdown(handle, how: u8)`: 0; `how` 0 read, 1 write, 2 both (`net`).
    Shutdown => "os_shutdown"(Handle,Byte);
    /// [0.2] `os_net_close(handle)`: 0; the handle is invalid afterwards (`net`).
    NetClose => "os_net_close"(Handle);
    /// [0.2] `os_tls_client(handle, host: &[u8], n: usize, ca_pem: &[u8], cert_pem: &[u8],
    /// key_pem: &[u8], alpn: &[u8], deadline_ms: u64)`: 0 after a verified TLS 1.3 client
    /// handshake (`net`).
    TlsClient => "os_tls_client"(Handle,Bytes,Word,Bytes,Bytes,Bytes,Bytes,U64);
    /// [0.2] `os_tls_alpn(handle, out: &mut [u8])`: length of the selected ALPN protocol, 0
    /// for none (`net`).
    TlsAlpn => "os_tls_alpn"(Handle,Buffer);
    /// [0.2] Upgrade a connected stream to a TLS 1.3 server that requires a client
    /// certificate chaining to the CA, which must be nonempty (an empty CA is `-EINVAL`,
    /// D-210). ALPN is a wire-format list.
    TlsServer => "os_tls_server"(Handle,Bytes,Bytes,Bytes,Bytes,U64);
    /// [0.2] `os_harden_process() -> i64`: 0 after core dumps are disabled and the process is
    /// made non-dumpable, both read back; `-ENOTSUP` without any change on a host other than
    /// Linux (`env`, D-206).
    HardenProcess => "os_harden_process"();
    /// [0.2] `os_file_stat(h, out: &mut [u8]) -> i64`: 64 after writing the mode, owner,
    /// group, the process's effective ids and the device, inode and link count of a file,
    /// directory or lock handle as eight little-endian words (`fs`, D-206).
    FileStat => "os_file_stat"(Handle,Buffer);
    /// [0.2] `os_tls_server_no_client_auth(handle, cert_pem: &[u8], key_pem: &[u8],
    /// alpn: &[u8], deadline_ms: u64) -> i64`: 0 after a TLS 1.3 server handshake that asks
    /// for no client certificate (`net`, D-210).
    TlsServerNoClientAuth => "os_tls_server_no_client_auth"(Handle,Bytes,Bytes,Bytes,U64);
    /// [0.2] `os_tcp_nodelay(handle, on: u8) -> i64`: 0 after `TCP_NODELAY` is set (`on`
    /// 1) or cleared (`on` 0) on a connected stream, plain or TLS; `on` above 1 is `-EINVAL`
    /// (`net`, D-213).
    TcpNodelay => "os_tcp_nodelay"(Handle,Byte);
    /// [0.2] `os_unix_connect(path: &[u8], n: usize, timeout_ms: u32) -> i64`: a stream
    /// handle connected to the Unix stream socket at a canonical absolute path with no link
    /// in any component (`net`, D-214).
    UnixConnect => "os_unix_connect"(Bytes,Word,U32);
    /// [0.2] `os_path_stat(path: &[u8], n: usize, out: &mut [u8]) -> i64`: 64 after writing
    /// the eight words of `os_file_stat` for the object a canonical absolute path names, no
    /// link in any component, the last included (`fs`, D-214).
    PathStat => "os_path_stat"(Bytes,Word,Buffer);
    /// [0.2] `os_signal_wait(timeout_ms: u32) -> i64`: the number of the next stop signal
    /// the process received (SIGINT 2, SIGQUIT 3, SIGTERM 15), waiting at most
    /// `timeout_ms`; 0 does not wait. The first call installs the handler (`env`, D-215).
    SignalWait => "os_signal_wait"(U32);
    /// [0.2] Nanoseconds from a steady clock, for measuring elapsed time.
    SteadyNs => "os_steady_ns"();
}

impl HostOp {
    /// The byte wipe has a total, compiler-owned implementation on every target.
    pub fn needs_external_runtime(self) -> bool {
        self != Self::Wipe
    }

    pub fn is_crypto(self) -> bool {
        matches!(
            self,
            Self::X25519Public
                | Self::X25519Shared
                | Self::MlKem768Public
                | Self::MlKem768Decap
                | Self::MlDsa65Verify
                | Self::ChachaSeal
                | Self::ChachaOpen
                | Self::Argon2id
                | Self::BlsSign
        )
    }

    /// Whether the operation was added by the 0.2 profile (ch. 01 §8.11): the
    /// operations appended after `os_file_snapshot`.
    pub fn is_02(self) -> bool {
        self >= Self::EnvGet
    }

    /// The result type: every host operation returns `i64`, a count or status, negative
    /// on error.
    pub fn return_type(self) -> Ty {
        Ty::Int(IntTy::I64)
    }

    /// The effect the operation is charged to in the 0.2 profile (ch. 01 §8.11), `None` for
    /// the pure ones (`os_wipe` and the crypto operations). The 0.1 toolchain charges every
    /// host operation to `io` and does not consult this table.
    pub fn effect(self) -> Option<Effect> {
        use HostOp::*;
        match self {
            // Process hardening changes process attributes, as the environment describes the
            // process: it is charged to `env` (D-206).
            // So is waiting for a stop signal from the process's environment (D-215).
            Arg | EnvGet | HardenProcess | SignalWait => Some(Effect::Env),
            Open | ReadAt | Read | Write | Sync | Close | Mkdir | Unlink | Link | FileSnapshot | DirNext
            | Temporary | FileStat | PathStat => Some(Effect::Fs),
            SteadyMs | SteadyNs | UnixSeconds | UnixMs | Sleep | SleepUntil => Some(Effect::Time),
            Random => Some(Effect::Rand),
            Connect | TlsConnect | TlsVerified | TlsPeerDer | Listen | LocalPort | Accept | Recv | Send
            | Shutdown | NetClose | TlsClient | TlsAlpn | TlsServer | TlsServerNoClientAuth | TcpNodelay
            | UnixConnect => {
                Some(Effect::Net)
            }
            Wipe | X25519Public | X25519Shared | MlKem768Public | MlKem768Decap | MlDsa65Verify
            | ChachaSeal | ChachaOpen | Argon2id | BlsSign => None,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn table_is_consistent() {
        for (k, op) in HostOp::ALL.iter().enumerate() {
            assert_eq!(HostOp::named_02(op.name()), Some(*op));
            assert_eq!(HostOp::named(op.name()), (!op.is_02()).then_some(*op));
            // `is_02` relies on the 0.2 operations being appended after `FileSnapshot`.
            assert_eq!(op.return_type(), Ty::Int(IntTy::I64));
            assert_eq!(op.is_02(), k >= 31, "{op:?}");
            if op.is_crypto() || *op == HostOp::Wipe {
                assert_eq!(op.effect(), None);
            } else {
                assert!(op.effect().is_some(), "{op:?}");
            }
        }
        // 04 §9.12: the 31 host operations of 0.1 and the 21 of 0.2.
        assert_eq!(HostOp::ALL.len(), 52);
        assert_eq!(HostOp::ALL[51], HostOp::SteadyNs);
        assert_eq!(HostOp::SteadyNs.effect(), Some(Effect::Time));
        assert!(HostOp::SteadyNs.params().is_empty());
        assert_eq!(HostOp::ALL.iter().filter(|op| op.is_02()).count(), 21);
        assert_eq!(HostOp::TlsServer.effect(), Some(Effect::Net));
        // D-206: appended, so every earlier operation keeps its position and tag.
        assert_eq!(HostOp::ALL[43], HostOp::TlsServer);
        assert_eq!(HostOp::HardenProcess.effect(), Some(Effect::Env));
        assert!(HostOp::HardenProcess.params().is_empty());
        assert_eq!(HostOp::FileStat.effect(), Some(Effect::Fs));
        assert_eq!(HostOp::FileStat.params().len(), 2);
        assert_eq!(HostOp::named("os_file_stat"), None);
        assert_eq!(HostOp::named_02("os_harden_process"), Some(HostOp::HardenProcess));
        // D-210: appended after D-206's two.
        assert_eq!(HostOp::ALL[46], HostOp::TlsServerNoClientAuth);
        assert_eq!(HostOp::TlsServerNoClientAuth.effect(), Some(Effect::Net));
        assert_eq!(HostOp::TlsServerNoClientAuth.params().len(), 5);
        assert_eq!(HostOp::named_02("os_tls_server_no_client_auth"), Some(HostOp::TlsServerNoClientAuth));
        // D-213: appended after D-210's.
        assert_eq!(HostOp::ALL[47], HostOp::TcpNodelay);
        assert_eq!(HostOp::TcpNodelay.effect(), Some(Effect::Net));
        assert_eq!(HostOp::TcpNodelay.params().len(), 2);
        assert_eq!(HostOp::TcpNodelay.params()[1].formal(), (ParamMode::Value, Ty::Int(IntTy::U8)));
        assert_eq!(HostOp::named("os_tcp_nodelay"), None);
        // D-214: appended after D-213's.
        assert_eq!(HostOp::ALL[48], HostOp::UnixConnect);
        assert_eq!(HostOp::ALL[49], HostOp::PathStat);
        assert_eq!(HostOp::UnixConnect.effect(), Some(Effect::Net));
        assert_eq!(HostOp::PathStat.effect(), Some(Effect::Fs));
        assert_eq!(HostOp::UnixConnect.params().len(), 3);
        assert_eq!(HostOp::UnixConnect.params()[2].formal(), (ParamMode::Value, Ty::Int(IntTy::U32)));
        assert_eq!(HostOp::PathStat.params().len(), 3);
        assert_eq!(HostOp::named("os_unix_connect"), None);
        assert_eq!(HostOp::named_02("os_path_stat"), Some(HostOp::PathStat));
        // D-215: appended after D-214's.
        assert_eq!(HostOp::ALL[50], HostOp::SignalWait);
        assert_eq!(HostOp::SignalWait.effect(), Some(Effect::Env));
        assert_eq!(HostOp::SignalWait.params().len(), 1);
        assert_eq!(HostOp::SignalWait.params()[0].formal(), (ParamMode::Value, Ty::Int(IntTy::U32)));
        assert_eq!(HostOp::named("os_signal_wait"), None);
        assert_eq!(HostOp::named_02("os_signal_wait"), Some(HostOp::SignalWait));
        assert_eq!(HostOp::Recv.params().len(), 5);
        assert_eq!(HostParam::U64.formal(), (ParamMode::Value, Ty::Int(IntTy::U64)));
        assert_eq!(HostOp::Recv.return_type(), Ty::Int(IntTy::I64));
        assert_eq!(HostOp::Recv.effect(), Some(Effect::Net));
        assert_eq!(HostOp::Arg.effect(), Some(Effect::Env));
        assert_eq!(HostOp::Read.effect(), Some(Effect::Fs));
    }

    #[test]
    fn host_op_tags_are_variant_names() {
        assert_eq!(serde_json::to_string(&HostOp::FileSnapshot).unwrap(), "\"FileSnapshot\"");
        assert_eq!(serde_json::to_string(&HostOp::TlsAlpn).unwrap(), "\"TlsAlpn\"");
        let back: HostOp = serde_json::from_str("\"NetClose\"").unwrap();
        assert_eq!(back, HostOp::NetClose);
    }
}
