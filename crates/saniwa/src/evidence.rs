//! The hostile evidence boundary (Kotowari A2 §§2–6). References are table indices.
//! Encoding and decoding both require a well-scoped, reachable DAG. Neither operation
//! admits a declaration or says anything about whether the term proves the selected goal.

mod parse;
mod structure;

use makoto_base::{digest, to_canonical, Diagnostic, Digest, DigestKind, Span};
use serde_json::{json, Value};

/// W0100 — malformed, noncanonical, or unsupported evidence encoding.
const FORMAT: &str = "W0100";
/// W0101 — evidence exceeds a structural limit of the replay profile.
const LIMIT: &str = "W0101";
/// W0102 — malformed indices, scoping, reachability, or declaration ordering.
const STRUCTURE: &str = "W0102";
/// W0103 — evidence is bound to a different verifier base or selected goal.
const ENVELOPE: &str = "W0103";

fn error(code: &str, message: &'static str) -> Diagnostic {
    Diagnostic::error(code, Span::DUMMY, message)
}

fn check_natural(digits: &str) -> Result<()> {
    if digits.is_empty()
        || !digits.bytes().all(|b| b.is_ascii_digit())
        || (digits.len() > 1 && digits.starts_with('0'))
    {
        return Err(error(FORMAT, "invalid natural literal"));
    }
    Ok(())
}

type Result<T> = std::result::Result<T, Diagnostic>;

pub const PROFILE: &str = "saniwa/0.1";
pub const MAX_EVIDENCE_BYTES: usize = 134_217_728;

#[derive(Clone, Copy)]
struct Limits {
    bytes: usize,
    names: usize,
    component: usize,
    levels: usize,
    exprs: usize,
    decls: usize,
    universes: usize,
    binders: usize,
    height: usize,
    digits: usize,
    string: usize,
}

const LIMITS: Limits = Limits {
    bytes: MAX_EVIDENCE_BYTES,
    names: 262_144,
    component: 1_024,
    levels: 262_144,
    exprs: 2_097_152,
    decls: 16_384,
    universes: 32,
    binders: 4_096,
    height: 16_384,
    digits: 4_096,
    string: 65_536,
};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EvidenceGoal {
    pub id: String,
    pub digest: Digest,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Name {
    Anonymous,
    Str(u32, String),
    Num(u32, u32),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Level {
    Zero,
    Succ(u32),
    Max(u32, u32),
    IMax(u32, u32),
    Param(u32),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Expr {
    BVar(u64),
    Sort(u32),
    Const(u32, Vec<u32>),
    Aux(u32, Vec<u32>),
    App(u32, u32),
    Lambda(u32, u32, u32),
    Forall(u32, u32, u32),
    Let(u32, u32, u32, u32),
    Nat(String),
    Str(String),
    Proj(u32, u64, u32),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Hint {
    Abbrev,
    Opaque,
    Regular(u32),
}

/// An absent hint encodes a theorem. All definitions use one explicit hint.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Decl {
    pub lp: Vec<u32>,
    pub ty: u32,
    pub val: u32,
    pub hint: Option<Hint>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Evidence {
    pub base: Digest,
    pub goal: EvidenceGoal,
    pub names: Vec<Name>,
    pub levels: Vec<Level>,
    pub exprs: Vec<Expr>,
    pub decls: Vec<Decl>,
    pub proof: u32,
}

impl Evidence {
    pub fn decode(bytes: &[u8]) -> Result<Self> {
        parse::decode(bytes, LIMITS)
    }

    /// Decode for a verifier-selected goal. Check the envelope before checking scope
    /// and reachability or handing the object to the kernel worker.
    pub fn decode_bound(bytes: &[u8], base: Digest, id: &str, goal: Digest) -> Result<Self> {
        parse::decode_for(bytes, LIMITS, Some((base, id, goal)))
    }

    /// Encode in Makoto canonical JSON, with no terminal newline.
    pub fn encode(&self) -> Result<Vec<u8>> {
        structure::validate(self, LIMITS)?;
        let mut out = Encoder(Vec::new());
        out.put(b"{\"base\":")?;
        out.value(json!(self.base))?;
        out.put(b",\"decls\":")?;
        out.table(&self.decls, Decl::wire)?;
        out.put(b",\"evidence\":1,\"exprs\":")?;
        out.table(&self.exprs, Expr::wire)?;
        out.put(b",\"goal\":{\"digest\":")?;
        out.value(json!(self.goal.digest))?;
        out.put(b",\"id\":")?;
        out.string(&self.goal.id)?;
        out.put(b"},\"levels\":")?;
        out.table(&self.levels, Level::wire)?;
        out.put(b",\"names\":")?;
        out.table(&self.names, Name::wire)?;
        out.put(b",\"profile\":\"saniwa/0.1\",\"proof\":")?;
        out.value(json!(self.proof))?;
        out.put(b"}")?;
        Ok(out.0)
    }

    pub fn digest(&self) -> Result<Digest> {
        Ok(digest(DigestKind::Evidence, &self.encode()?))
    }

    pub fn bind(&self, base: Digest, id: &str, goal: Digest) -> Result<()> {
        if self.base != base {
            return Err(error(
                ENVELOPE,
                "evidence base digest differs from the generated base",
            ));
        }
        if self.goal.id != id || self.goal.digest != goal {
            return Err(error(
                ENVELOPE,
                "evidence goal differs from the selected goal",
            ));
        }
        Ok(())
    }
}

struct Encoder(Vec<u8>);

impl Encoder {
    fn put(&mut self, bytes: &[u8]) -> Result<()> {
        if bytes.len() > MAX_EVIDENCE_BYTES - self.0.len() {
            return Err(error(LIMIT, "evidence exceeds the byte limit"));
        }
        self.0.extend_from_slice(bytes);
        Ok(())
    }

    fn value(&mut self, v: Value) -> Result<()> {
        let text = to_canonical(&v).map_err(|_| error(FORMAT, "invalid canonical JSON scalar"))?;
        self.put(text.as_bytes())
    }

    // A goal id has no separate byte limit. Encode it in pieces so even a string
    // consisting entirely of control characters cannot force an oversized allocation.
    fn string(&mut self, mut s: &str) -> Result<()> {
        self.put(b"\"")?;
        while !s.is_empty() {
            let end = s.floor_char_boundary(s.len().min(4096));
            let (part, rest) = s.split_at(end);
            let text = to_canonical(&json!(part)).map_err(|_| error(FORMAT, "invalid string"))?;
            self.put(&text.as_bytes()[1..text.len() - 1])?;
            s = rest;
        }
        self.put(b"\"")
    }

    fn table<T>(&mut self, entries: &[T], wire: fn(&T) -> Value) -> Result<()> {
        self.put(b"[")?;
        for (i, entry) in entries.iter().enumerate() {
            if i != 0 {
                self.put(b",")?;
            }
            self.value(wire(entry))?;
        }
        self.put(b"]")
    }
}

impl Name {
    fn wire(&self) -> Value {
        match self {
            Self::Anonymous => json!(["a"]),
            Self::Str(n, s) => json!(["s", n, s]),
            Self::Num(n, k) => json!(["n", n, k]),
        }
    }
}

impl Level {
    fn wire(&self) -> Value {
        match self {
            Self::Zero => json!(["z"]),
            Self::Succ(l) => json!(["s", l]),
            Self::Max(l, r) => json!(["m", l, r]),
            Self::IMax(l, r) => json!(["i", l, r]),
            Self::Param(n) => json!(["p", n]),
        }
    }
}

impl Expr {
    fn wire(&self) -> Value {
        match self {
            Self::BVar(i) => json!(["b", i]),
            Self::Sort(l) => json!(["u", l]),
            Self::Const(n, ls) => json!(["c", n, ls]),
            Self::Aux(d, ls) => json!(["x", d, ls]),
            Self::App(f, a) => json!(["a", f, a]),
            Self::Lambda(n, t, b) => json!(["l", n, t, b]),
            Self::Forall(n, t, b) => json!(["p", n, t, b]),
            Self::Let(n, t, v, b) => json!(["z", n, t, v, b]),
            Self::Nat(d) => json!(["n", d]),
            Self::Str(s) => json!(["t", s]),
            Self::Proj(n, i, e) => json!(["j", n, i, e]),
        }
    }
}

impl Decl {
    fn wire(&self) -> Value {
        match self.hint {
            None => json!({"k":"thm","lp":self.lp,"ty":self.ty,"val":self.val}),
            Some(h) => {
                let hint = match h {
                    Hint::Abbrev => json!(["a"]),
                    Hint::Opaque => json!(["o"]),
                    Hint::Regular(n) => json!(["r", n]),
                };
                json!({"hint":hint,"k":"def","lp":self.lp,"ty":self.ty,"val":self.val})
            }
        }
    }
}

#[cfg(test)]
mod tests;
