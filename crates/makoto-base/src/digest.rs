//! Domain-separated digests (`kotowari/05-toolchain.md` §6.1).
//!
//! `digest(kind, bytes) = SHA-256("makoto." ‖ kind ‖ ".v1" ‖ 0x00 ‖ bytes)`.
//!
//! The domain tag makes a digest of one kind of object unusable as the digest of another.

use serde::{Deserialize, Deserializer, Serialize, Serializer};
use sha2::{Digest as _, Sha256};
use std::fmt;
use std::str::FromStr;

/// What a digest is a digest of. The tag string is part of the hashed input.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum DigestKind {
    /// The raw bytes of one source file.
    Source,
    /// The sorted `(path, role, digest)` list of a package's sources.
    SourceTree,
    /// A module's sealed interface (`kotowari/02-specification.md` §10.1).
    Interface,
    /// Approval of the sealed interfaces and release policy of a linked package.
    Review,
    /// The canonical serialization of a Core program.
    Core,
    /// The generated trusted definitions of a package.
    Definitions,
    /// One goal.
    Goal,
    /// One proof script.
    Script,
    /// One evidence object.
    Evidence,
    /// The trusted logic prelude.
    Prelude,
    /// The untrusted proof library and portfolio.
    ProofLibrary,
    /// The replay base a piece of evidence is bound to: kernel build, support modules,
    /// prelude, definitions and the ordered goal list (`kotowari/A2-evidence.md`).
    Base,
    /// The generated C translation unit.
    GeneratedC,
    /// The build recipe: tool invocations, flags and environment allow-list.
    Recipe,
    /// A tool binary or a whole toolchain build.
    Tool,
    /// The built artifact.
    Artifact,
    /// A policy file.
    Policy,
    /// An Ofuda's canonical bytes.
    Ofuda,
    /// [0.2] The canonical Core of one intrinsic record's clauses (`kotowari/05-toolchain.md`
    /// §11.5, `intrinsics[].contract`). The tag is spelled as the specification writes it.
    IntrinsicContract,
}

impl DigestKind {
    pub fn tag(self) -> &'static str {
        match self {
            DigestKind::Source => "source",
            DigestKind::SourceTree => "source-tree",
            DigestKind::Interface => "interface",
            DigestKind::Review => "review",
            DigestKind::Core => "core",
            DigestKind::Definitions => "definitions",
            DigestKind::Goal => "goal",
            DigestKind::Script => "script",
            DigestKind::Evidence => "evidence",
            DigestKind::Prelude => "prelude",
            DigestKind::ProofLibrary => "proof-library",
            DigestKind::Base => "base",
            DigestKind::GeneratedC => "generated-c",
            DigestKind::Recipe => "recipe",
            DigestKind::Tool => "tool",
            DigestKind::Artifact => "artifact",
            DigestKind::Policy => "policy",
            DigestKind::Ofuda => "ofuda",
            DigestKind::IntrinsicContract => "intrinsic_contract",
        }
    }
}

/// A SHA-256 digest, written `sha256:<64 lower-case hex digits>`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Digest(pub [u8; 32]);

/// Hash `bytes` under the domain of `kind`.
pub fn digest(kind: DigestKind, bytes: &[u8]) -> Digest {
    let mut h = Sha256::new();
    h.update(b"makoto.");
    h.update(kind.tag().as_bytes());
    h.update(b".v1\0");
    h.update(bytes);
    Digest(h.finalize().into())
}

const PREFIX: &[u8] = b"sha256:";
const TEXT_LEN: usize = PREFIX.len() + 64;

impl Digest {
    // Format directly into a stack buffer so Display and serde can borrow
    // the complete spelling without allocating either part of it.
    fn render<'a>(&self, buf: &'a mut [u8; TEXT_LEN]) -> &'a str {
        const HEX: &[u8; 16] = b"0123456789abcdef";
        let (prefix, digits) = buf.split_at_mut(PREFIX.len());
        prefix.copy_from_slice(PREFIX);
        for (pair, b) in digits.chunks_exact_mut(2).zip(self.0) {
            pair[0] = HEX[usize::from(b >> 4)];
            pair[1] = HEX[usize::from(b & 15)];
        }
        std::str::from_utf8(buf).expect("ASCII digest spelling")
    }

    pub fn to_hex(&self) -> String {
        self.render(&mut [0; TEXT_LEN])[PREFIX.len()..].to_owned()
    }
}

impl fmt::Display for Digest {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.render(&mut [0; TEXT_LEN]))
    }
}

impl fmt::Debug for Digest {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, f)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ParseDigestError;

impl fmt::Display for ParseDigestError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "expected `sha256:` followed by 64 lower-case hex digits")
    }
}

impl std::error::Error for ParseDigestError {}

impl FromStr for Digest {
    type Err = ParseDigestError;

    fn from_str(s: &str) -> Result<Self, Self::Err> {
        let hex = s.strip_prefix("sha256:").ok_or(ParseDigestError)?;
        if hex.len() != 64 {
            return Err(ParseDigestError);
        }
        let mut out = [0u8; 32];
        for (i, pair) in hex.as_bytes().chunks(2).enumerate() {
            let hi = hex_val(pair[0]).ok_or(ParseDigestError)?;
            let lo = hex_val(pair[1]).ok_or(ParseDigestError)?;
            out[i] = hi << 4 | lo;
        }
        Ok(Digest(out))
    }
}

fn hex_val(b: u8) -> Option<u8> {
    match b {
        b'0'..=b'9' => Some(b - b'0'),
        b'a'..=b'f' => Some(b - b'a' + 10),
        _ => None, // upper-case hex is not canonical
    }
}

impl Serialize for Digest {
    fn serialize<S: Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        s.serialize_str(self.render(&mut [0; TEXT_LEN]))
    }
}

impl<'de> Deserialize<'de> for Digest {
    fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        let s = String::deserialize(d)?;
        s.parse().map_err(serde::de::Error::custom)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn domains_are_separated() {
        let a = digest(DigestKind::Source, b"x");
        let b = digest(DigestKind::Artifact, b"x");
        assert_ne!(a, b);
        assert_eq!(a, digest(DigestKind::Source, b"x"));
    }

    #[test]
    fn matches_the_definition() {
        let mut h = Sha256::new();
        h.update(b"makoto.goal.v1\0hello");
        let expect: [u8; 32] = h.finalize().into();
        assert_eq!(digest(DigestKind::Goal, b"hello").0, expect);
    }

    #[test]
    fn renders_every_byte_in_lowercase_hex() {
        for group in 0..8 {
            let bytes = std::array::from_fn(|i| (32 * group + i) as u8);
            let expected: String = bytes.iter().map(|b| format!("{b:02x}")).collect();
            let d = Digest(bytes);
            assert_eq!(d.to_hex(), expected);
            let spelling = format!("sha256:{expected}");
            assert_eq!(d.to_string(), spelling);
            assert_eq!(format!("{d:?}"), spelling);
            assert_eq!(format!("{d:>80.5}"), spelling);
            assert_eq!(serde_json::to_value(d).unwrap(), spelling);
            assert_eq!(
                serde_json::to_string(&d).unwrap(),
                format!(r#""{spelling}""#)
            );
        }
    }

    #[test]
    fn text_round_trip_and_strictness() {
        let d = digest(DigestKind::Core, b"");
        let s = d.to_string();
        assert!(s.starts_with("sha256:") && s.len() == 71);
        assert_eq!(s.parse::<Digest>().unwrap(), d);
        assert!(s.to_uppercase().parse::<Digest>().is_err());
        assert!("sha256:abc".parse::<Digest>().is_err());
        assert!(s.trim_start_matches("sha256:").parse::<Digest>().is_err());
        let j = serde_json::to_string(&d).unwrap();
        assert_eq!(serde_json::from_str::<Digest>(&j).unwrap(), d);
    }
}
