//! Checked native host calls. Reference parameters carry a bounded byte slice.
use crate::{IntTy, ParamMode, Ty};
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
                    Bytes | Buffer => unreachable!(),
                }),
            ),
        }
    }
}

macro_rules! host_calls {
    ($( $id:ident => $name:literal ($($p:ident),*); )+) => {
        #[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
        pub enum HostOp { $( $id, )+ }
        impl HostOp {
            pub fn named(name: &str) -> Option<Self> {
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
}
