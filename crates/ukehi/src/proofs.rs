//! Proof-script files `proofs/<module>/<item>.proof` (appendix A2 §7) and the default
//! scripts and elaboration wrapper of appendix A1 §8.7.
//!
//! Scripts are untrusted package source: Ukehi only parses them, keys them by obligation id,
//! digests them and reports staleness; it never interprets their content.

use crate::emit::LeanBundle;
use crate::model::*;
use crate::names::*;
use makoto_base::{digest, Diagnostic, Digest, DigestKind, Span};
use makoto_core::{Hint, Program};
use std::collections::BTreeMap;

const HEADER: &str = "-- @goal";

/// One entry of a proof-script file.
#[derive(Clone, Debug, PartialEq)]
pub struct ProofEntry {
    pub id: String,
    /// The goal digest the script was written for.
    pub recorded: Digest,
    /// The script after normalization (A2 §7): LF line endings, trailing blank lines removed,
    /// no terminal LF.
    pub script: String,
    /// `digest(script, normalized bytes)`.
    pub script_digest: Digest,
    /// 1-based line of the header.
    pub line: u32,
}

/// A parsed proof-script file.
#[derive(Clone, Debug, PartialEq)]
pub struct ProofFile {
    /// Package-relative path, `proofs/<module>/<item>.proof`.
    pub path: String,
    pub module: String,
    /// The item component of the obligation ids it may contain (`@example<k>` for examples).
    pub item: String,
    pub entries: Vec<ProofEntry>,
}

/// Normalize a script (A2 §7): CRLF becomes LF; trailing lines containing only ASCII spaces
/// or tabs are removed; the rest is joined by LF with no terminal LF.
pub fn normalize_script(text: &str) -> String {
    let unix = text.replace("\r\n", "\n");
    let mut lines: Vec<&str> = unix.split('\n').collect();
    while lines.last().is_some_and(|l| l.chars().all(|c| c == ' ' || c == '\t')) {
        lines.pop();
    }
    lines.join("\n")
}

/// `digest(script, normalized bytes)`.
pub fn script_digest(normalized: &str) -> Digest {
    digest(DigestKind::Script, normalized.as_bytes())
}

fn file_error(code: &str, path: &str, line: u32, msg: impl Into<String>) -> Diagnostic {
    Diagnostic::error(code, Span::DUMMY, format!("{path}:{line}: {}", msg.into()))
}

/// Split `proofs/<module>/<item>.proof`.
fn split_path(path: &str) -> Option<(String, String)> {
    let rest = path.strip_prefix("proofs/")?;
    let (module, file) = rest.split_once('/')?;
    let item = file.strip_suffix(".proof")?;
    let item_ok = is_ident(item)
        || item.strip_prefix("@example").is_some_and(|k| !k.is_empty() && !k.starts_with('0') && k.chars().all(|c| c.is_ascii_digit()));
    if is_ident(module) && item_ok {
        Some((module.to_string(), item.to_string()))
    } else {
        None
    }
}

/// Parse one proof-script file. Errors: a malformed header (`U0101`), text other than blank
/// and comment lines before the first header (`U0102`), a bad path (`U0106`).
pub fn parse_proof_file(path: &str, text: &str) -> Result<ProofFile, Vec<Diagnostic>> {
    let mut errs = Vec::new();
    let (module, item) = match split_path(path) {
        Some(x) => x,
        None => {
            return Err(vec![file_error(U_PROOF_PATH, path, 0, "a proof-script file must be named `proofs/<module>/<item>.proof`")]);
        }
    };
    let unix = text.replace("\r\n", "\n");
    let mut entries = Vec::new();
    let mut current: Option<(String, Digest, u32, Vec<&str>)> = None;
    let finish = |cur: Option<(String, Digest, u32, Vec<&str>)>, entries: &mut Vec<ProofEntry>| {
        if let Some((id, recorded, line, lines)) = cur {
            let script = normalize_script(&lines.join("\n"));
            entries.push(ProofEntry { id, recorded, script_digest: script_digest(&script), script, line });
        }
    };
    for (i, line) in unix.split('\n').enumerate() {
        let n = i as u32 + 1;
        if line.starts_with(HEADER) {
            match parse_header(line) {
                Some((id, d)) => {
                    finish(current.take(), &mut entries);
                    current = Some((id, d, n, Vec::new()));
                }
                None => errs.push(file_error(U_PROOF_HEADER, path, n, "malformed header: expected `-- @goal <obligation id> sha256:<64 hex digits>`")),
            }
            continue;
        }
        match &mut current {
            Some((_, _, _, lines)) => lines.push(line),
            None => {
                let blank = line.chars().all(|c| c == ' ' || c == '\t');
                if !blank && !line.starts_with("--") {
                    errs.push(file_error(U_PROOF_PREAMBLE, path, n, "only blank lines and `--` comments may precede the first header"));
                }
            }
        }
    }
    finish(current, &mut entries);
    if errs.is_empty() {
        Ok(ProofFile { path: path.to_string(), module, item, entries })
    } else {
        Err(errs)
    }
}

/// `-- @goal <id> <digest>`: exactly one space between the parts.
fn parse_header(line: &str) -> Option<(String, Digest)> {
    let rest = line.strip_prefix("-- @goal ")?;
    let (id, d) = rest.split_once(' ')?;
    if id.is_empty() || d.contains(' ') || !well_formed_id(id) {
        return None;
    }
    Some((id.to_string(), d.parse().ok()?))
}

/// `<module>::<item>#s<site>.<class>.<n>` or `<module>::<item>#d.<class>.<n>`.
pub fn well_formed_id(id: &str) -> bool {
    parse_id(id).is_some()
}

/// The parts of an obligation id: module, item, site (`None` for a declaration), class, n.
pub fn parse_id(id: &str) -> Option<(String, String, Option<u32>, Class, u32)> {
    let (qual, rest) = id.split_once('#')?;
    let (module, item) = qual.split_once("::")?;
    let item_ok = is_ident(item)
        || item.strip_prefix("@example").is_some_and(|k| !k.is_empty() && !k.starts_with('0') && k.chars().all(|c| c.is_ascii_digit()));
    if !is_ident(module) || !item_ok {
        return None;
    }
    let mut parts = rest.split('.');
    let (loc, class, n) = (parts.next()?, parts.next()?, parts.next()?);
    if parts.next().is_some() {
        return None;
    }
    let num = |s: &str| -> Option<u32> {
        if s.is_empty() || (s.len() > 1 && s.starts_with('0')) || !s.chars().all(|c| c.is_ascii_digit()) {
            None
        } else {
            s.parse().ok()
        }
    };
    let site = match loc {
        "d" => None,
        s => Some(num(s.strip_prefix('s')?)?),
    };
    let n = num(n)?;
    if n == 0 {
        return None;
    }
    Some((module.to_string(), item.to_string(), site, Class::from_str(class)?, n))
}

/// Whether a stored script matches the regenerated goal.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ScriptState {
    /// The recorded digest is the regenerated goal digest.
    Current,
    /// The goal changed since the script was written; it is retried against the new goal.
    Stale { recorded: Digest, current: Digest },
}

/// The proof scripts of a package, checked against the regenerated goal list.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct ProofStore {
    pub files: Vec<ProofFile>,
    /// obligation id → (file index, entry index)
    index: BTreeMap<String, (usize, usize)>,
}

impl ProofStore {
    /// Index the files, rejecting duplicates (`U0103`), orphans (`U0104`) and entries filed
    /// under another item (`U0105`). Every error is reported.
    pub fn new(files: Vec<ProofFile>, obs: &Obligations) -> Result<ProofStore, Vec<Diagnostic>> {
        let mut errs = Vec::new();
        let mut index: BTreeMap<String, (usize, usize)> = BTreeMap::new();
        for (fi, f) in files.iter().enumerate() {
            for (ei, e) in f.entries.iter().enumerate() {
                if let Some((ofi, oei)) = index.get(&e.id) {
                    let other: &ProofFile = &files[*ofi];
                    errs.push(file_error(
                        U_PROOF_DUPLICATE,
                        &f.path,
                        e.line,
                        format!("a second entry for `{}` (the first is {}:{})", e.id, other.path, other.entries[*oei].line),
                    ));
                    continue;
                }
                if obs.get(&e.id).is_none() {
                    errs.push(file_error(U_PROOF_ORPHAN, &f.path, e.line, format!("`{}` is not an obligation of this package", e.id)));
                    continue;
                }
                let owner = format!("{}::{}", f.module, f.item);
                if !e.id.starts_with(&format!("{owner}#")) {
                    errs.push(file_error(U_PROOF_WRONG_ITEM, &f.path, e.line, format!("`{}` does not belong to `{owner}`", e.id)));
                    continue;
                }
                index.insert(e.id.clone(), (fi, ei));
            }
        }
        if errs.is_empty() {
            Ok(ProofStore { files, index })
        } else {
            Err(errs)
        }
    }

    /// The stored script for an obligation.
    pub fn lookup(&self, id: &str) -> Option<&ProofEntry> {
        self.index.get(id).map(|(f, e)| &self.files[*f].entries[*e])
    }

    /// Whether the stored script for `id` is current or stale against the bundle.
    pub fn state(&self, id: &str, bundle: &LeanBundle) -> Option<ScriptState> {
        let e = self.lookup(id)?;
        let g = bundle.goal(id)?;
        Some(if e.recorded == g.digest { ScriptState::Current } else { ScriptState::Stale { recorded: e.recorded, current: g.digest } })
    }

    /// Every stale entry, in file and entry order.
    pub fn stale(&self, bundle: &LeanBundle) -> Vec<(String, ScriptState)> {
        let mut out = Vec::new();
        for f in &self.files {
            for e in &f.entries {
                if let Some(s @ ScriptState::Stale { .. }) = self.state(&e.id, bundle) {
                    out.push((e.id.clone(), s));
                }
            }
        }
        out
    }
}

/// Render a proof-script file from entries `(id, goal digest, script)`: each entry is its
/// header line followed by the script, and entries are separated by one empty line.
pub fn write_proof_file(entries: &[(String, Digest, String)]) -> String {
    let mut out = String::new();
    for (k, (id, d, script)) in entries.iter().enumerate() {
        if k > 0 {
            out.push('\n');
        }
        out.push_str(&format!("{HEADER} {id} {d}\n"));
        let s = normalize_script(script);
        if !s.is_empty() {
            out.push_str(&s);
            out.push('\n');
        }
    }
    out
}

/// Rewrite the recorded digest of one entry's header, leaving every other byte unchanged
/// (what `kamotsu prove` does after a stale script is accepted again). Returns `None` if the
/// file has no header for `id`.
pub fn rewrite_digest(text: &str, id: &str, new: &Digest) -> Option<String> {
    let mut found = false;
    let mut out = String::with_capacity(text.len());
    for (k, line) in text.split('\n').enumerate() {
        if k > 0 {
            out.push('\n');
        }
        let (body, cr) = match line.strip_suffix('\r') {
            Some(b) => (b, "\r"),
            None => (line, ""),
        };
        match parse_header(body) {
            Some((hid, _)) if hid == id && !found => {
                found = true;
                out.push_str(&format!("{HEADER} {id} {new}{cr}"));
            }
            _ => out.push_str(line),
        }
    }
    found.then_some(out)
}

/// The default script of an obligation with no stored script, from its hint (A1 §8.7).
pub fn default_script(p: &Program, o: &Obligation) -> String {
    match &o.hint {
        None | Some(Hint::Auto) => "ukehi_auto".into(),
        Some(Hint::Arith) => "ukehi_arith".into(),
        Some(Hint::Bits) => "ukehi_bits".into(),
        Some(Hint::Compute) => "ukehi_compute".into(),
        Some(Hint::Unfold(fs)) => {
            let names: Vec<String> = fs
                .iter()
                .filter_map(|f| p.spec_fns.get(f.index()))
                .filter(|sf| is_ident(&sf.name.module))
                .filter_map(|sf| spec_component(&sf.name.name, sf.span).ok().map(|n| format!("MakotoPkg.m_{}.sf_{n}", sf.name.module)))
                .collect();
            format!("ukehi_unfold [{}]", names.join(", "))
        }
    }
}

/// The elaboration wrapper for goal number `n` (A1 §8.7).
pub fn wrapper(n: usize, script: &str) -> String {
    let mut out = format!(
        "import Makoto.Proof.Auto\nimport MakotoPkg.Defs\nimport MakotoPkg.Goals\ntheorem MakotoEvidence.ev : MakotoPkg.Goals.G{n} := by\n  unfold MakotoPkg.Goals.G{n}\n"
    );
    for line in normalize_script(script).split('\n') {
        if !line.is_empty() {
            out.push_str("  ");
            out.push_str(line);
        }
        out.push('\n');
    }
    out
}
