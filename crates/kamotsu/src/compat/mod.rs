//! Compatibility of two frozen closures of one package (`kotowari/05-toolchain.md`).
//!
//! `kamotsu compat` compares two [`Frozen`] closures and issues a replayable certificate
//! for `compatible` or `incompatible`. An update preview asks [`label`] what the
//! certificates under a directory establish for one changed package.

mod certificate;
mod decision;
mod diagnostic;
#[cfg(test)]
mod label_tests;
mod proof;
mod search;
mod surface;

use certificate::Certificate;
use crate::commands::{Ctx, FAILURE, INFRASTRUCTURE, SUCCESS};
use crate::package::frozen::{freeze, Frozen};
use crate::{codes, Package};
use decision::{Open, Pair, VerifyError};
use makoto_base::{Diagnostic, Diagnostics, Digest, SourceMap, Span};
use serde_json::{json, Value};
use std::fs;
use std::path::Path;

/// Where `kamotsu compat` publishes certificates and an update preview looks for them when
/// no `--cert-dir` is given, relative to the control directory.
pub(crate) const DEFAULT_DIR: &str = "target/kamotsu/compat/v1";
const MAX_CANDIDATES: usize = 16;
const MAX_PAIR_ENTRIES: usize = 4096;

/// What the replayed certificates establish for one changed package of an update.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[allow(dead_code, reason = "the certified labels come from replayed certificates")]
pub(crate) enum Label {
    /// A valid certificate says `compatible`.
    CertifiedCompatible,
    /// A valid certificate says `incompatible`.
    CertifiedIncompatible,
    /// No certificate for this pair replays.
    Unchecked,
}

impl Label {
    /// The value of `label` in an update record.
    #[allow(dead_code, reason = "read by the update preview")]
    pub(crate) fn as_str(self) -> &'static str {
        match self {
            Label::CertifiedCompatible => "certified_compatible",
            Label::CertifiedIncompatible => "certified_incompatible",
            Label::Unchecked => "unchecked",
        }
    }
}

/// The label of one pair, the certificate that decided it and, when unchecked, why.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Labeled {
    pub label: Label,
    /// The digest of the deciding certificate: the valid one with the smallest digest.
    pub certificate: Option<Digest>,
    /// Why the pair is unchecked.
    pub reason: Option<String>,
}

/// Label the oriented pair `old` to `new` from the certificates under
/// `cert_dir/<oldHex>/<newHex>/`, where the two names are the hexadecimal closure
/// identities. Every certificate there is replayed, at most 16, in digest order. None
/// valid, or more than 16, is `unchecked` with a reason. All valid certificates must
/// agree; two with different verdicts are an error (`K0211`, `conflicting valid verdicts`).
#[allow(dead_code, reason = "called by the update preview")]
pub(crate) fn label(old: &Frozen, new: &Frozen, cert_dir: &Path) -> Result<Labeled, Diagnostic> {
    let unchecked = |reason: &str| Labeled { label: Label::Unchecked, certificate: None, reason: Some(reason.into()) };
    let dir = certificate::pair_dir(cert_dir, old.id, new.id);
    let entries = match fs::read_dir(&dir) {
        Ok(entries) => entries,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(unchecked("no certificate")),
        Err(_) => return Ok(unchecked("cannot read certificate directory")),
    };
    let mut candidates = Vec::new();
    for (i, entry) in entries.enumerate() {
        if i == MAX_PAIR_ENTRIES { return Ok(unchecked("too many directory entries")); }
        let Ok(entry) = entry else { return Ok(unchecked("cannot list certificates")) };
        // Finish the bounded scan even after the 17th candidate so the reason
        // for an overfull directory is independent of filesystem entry order.
        if candidates.len() > MAX_CANDIDATES { continue; }
        let name = entry.file_name();
        let bytes = name.as_encoded_bytes();
        if bytes.len() == 64 && bytes.iter().all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(b)) {
            candidates.push(entry.path());
        }
    }
    if candidates.len() > MAX_CANDIDATES { return Ok(unchecked("too many certificates")); }
    if candidates.is_empty() { return Ok(unchecked("no certificate")); }
    candidates.sort();
    let (Ok(a), Ok(b)) = (old.compile(cert_dir), new.compile(cert_dir)) else {
        return Ok(unchecked("cannot compile certificate inputs"));
    };
    let pair = match Pair::new(old, new, a, b) {
        Ok(p) => p, Err(r) => return Ok(unchecked(&r)),
    };
    let mut chosen: Option<Labeled> = None;
    let mut inconclusive = false;
    for path in candidates {
        let Ok(cert) = Certificate::read(&path.join("record.json"), old.id, new.id) else { continue };
        match pair.verify(&cert) {
            Ok(()) => {}
            Err(VerifyError::Rejected(_)) => continue,
            Err(VerifyError::Inconclusive(_)) => { inconclusive = true; continue; }
        }
        let label = if cert.record.verdict == "compatible" { Label::CertifiedCompatible } else { Label::CertifiedIncompatible };
        if chosen.as_ref().is_some_and(|l| l.label != label) {
            return Err(rejection("conflicting valid verdicts"));
        }
        chosen.get_or_insert_with(|| Labeled { label, certificate: Some(cert.id()), reason: None });
    }
    Ok(chosen.unwrap_or_else(|| unchecked(if inconclusive { "certificate replay inconclusive" } else { "no valid certificate" })))
}

fn rejection(reason: &str) -> Diagnostic {
    Diagnostic::error(codes::COMPAT_CERTIFICATE, Span::DUMMY, format!("compatibility certificate rejected: {reason}"))
}

fn input_failure(ctx: &Ctx, side: &str, path: &Path, ds: &Diagnostics, map: &SourceMap) -> i32 {
    for d in ds.iter() {
        let mut message = d.clone();
        message.message = format!("cannot freeze {side} compatibility input {}: [{}] {}", path.display(), d.code, d.message);
        message.code = codes::COMPAT_INPUT.into();
        ctx.reporter.diagnostic(&message, map);
    }
    crate::commands::exit_for(ds)
}

fn compile(ctx: &Ctx, side: &str, path: &Path, frozen: &Frozen) -> Result<Package, i32> {
    frozen.compile(path).map_err(|err| input_failure(ctx, side, path, &err.diagnostics, &err.map))
}

fn report(ctx: &Ctx, old: &Frozen, new: &Frozen, pair: Option<&Pair>,
          cert: Option<&Certificate>, open: &[Open], replayed: bool) -> i32 {
    let baseline = pair.map(|p| p.baseline);
    let added = pair.map(Pair::added);
    let empty = SourceMap::new();
    let verdict = cert.map_or("unknown", |c| &c.record.verdict);
    let id = cert.map(Certificate::id);
    let finding = cert.map_or(&Value::Null, |c| &c.record.finding);
    let example = pair.and_then(|pair| diagnostic::counterexample(pair, finding));
    let changes = pair.map(|pair| {
        let modules = |p: &Package| p.interfaces.iter().map(|i| (i.module.clone(), i.digest))
            .collect::<std::collections::BTreeMap<_, _>>();
        let (before, after) = (modules(&pair.a), modules(&pair.b));
        before.keys().chain(after.keys()).collect::<std::collections::BTreeSet<_>>()
            .into_iter().filter(|m| before.get(*m) != after.get(*m))
            .map(|m| json!({"module":m, "old":before.get(m), "new":after.get(m)})).collect::<Vec<_>>()
    });
    if let Some(changed) = &changes {
        for row in changed {
            ctx.reporter.status("Kotowari", format!("sealed interface changed in {}", row["module"].as_str().unwrap_or_default()));
        }
    }
    let narrowed: Vec<_> = cert.into_iter().flat_map(|c| &c.record.narrowed).collect();
    ctx.reporter.record("compat", json!({
        "package":old.closure.root,"from":old.id,"to":new.id,"baseline":baseline,
        "verdict":verdict,"added_modules":added,"narrowed":narrowed,"break":finding,
        "open":open,"certificate":id,"replayed":replayed,
        "counterexample":example, "interface_changes":changes,
    }));
    match verdict {
        "unknown" => {
            for o in open {
                let (map, span) = pair.map_or((&empty, Span::DUMMY), |p| p.location(&o.item, Some(o)));
                let mut d = Diagnostic::error(codes::COMPAT_UNKNOWN, span,
                    format!("compatibility unknown for {}: {}", o.item, o.reason));
                if let Some(goal) = &o.goal { d = d.with_note(format!("{} goal {goal}", o.rule)); }
                ctx.reporter.diagnostic(&d, map);
            }
            INFRASTRUCTURE
        }
        "incompatible" => {
            let (map, span) = pair.map_or((&empty, Span::DUMMY), |p| p.location(finding["item"].as_str().unwrap_or(""), None));
            let mut d = Diagnostic::error(codes::COMPAT_BREAK, span,
                format!("compatibility break in {}: {}", finding["item"].as_str().unwrap_or(""),
                    finding["rule"].as_str().unwrap_or("")));
            if let Some(ex) = &example {
                d = d.with_note(diagnostic::describe(ex));
            }
            ctx.reporter.diagnostic(&d, map);
            if ctx.reporter.format() == crate::report::Format::Human {
                ctx.reporter.text(format!("certified incompatible {}\n", id.expect("issued certificate")));
            }
            FAILURE
        }
        _ => {
            if ctx.reporter.format() == crate::report::Format::Human {
                ctx.reporter.text(format!("certified compatible {}\n", id.expect("issued certificate")));
                for name in narrowed { ctx.reporter.text(format!("narrowed: {name}\n")); }
                for (owner, module) in added.unwrap_or_default() { ctx.reporter.text(format!("added module: {owner}/{module}\n")); }
            }
            SUCCESS
        }
    }
}

/// Compare two local inputs or replay a record against those exact inputs. Paths other
/// than the default certificate directory are relative to the invocation directory.
pub fn run(ctx: &Ctx, from: &Path, to: &Path, subject: Option<&str>, cert_dir: Option<&Path>, replay: Option<&Path>) -> i32 {
    let empty = SourceMap::new();
    if cert_dir.is_some() && replay.is_some() || !ctx.request.replace.is_empty() || ctx.request.expect.is_some() {
        ctx.reporter.diagnostic(&Diagnostic::error(codes::USAGE, Span::DUMMY,
            "compat takes one certificate mode and accepts no replacements or plan approval"), &empty);
        return crate::commands::USAGE;
    }
    let reject = |why: &str| { ctx.reporter.diagnostic(&rejection(why), &empty); FAILURE };
    let capture = |side, path| freeze(path, subject).map_err(|ds| input_failure(ctx, side, path, &ds, &empty));
    let old = match capture("OLD", from) { Ok(f) => f, Err(code) => return code };
    let new = match capture("NEW", to) { Ok(f) => f, Err(code) => return code };
    if old.closure.root != new.closure.root {
        ctx.reporter.diagnostic(&Diagnostic::error(codes::COMPAT_NAME, Span::DUMMY, format!(
            "compatibility inputs name different packages: {} and {}", old.closure.root, new.closure.root)), &empty);
        return FAILURE;
    }
    let a = match compile(ctx, "OLD", from, &old) { Ok(p) => p, Err(code) => return code };
    let b = match compile(ctx, "NEW", to, &new) { Ok(p) => p, Err(code) => return code };
    let pair = match Pair::new(&old, &new, a, b) {
        Ok(p) => p,
        Err(reason) => {
            if replay.is_some() { return reject(&reason); }
            let open = Open::at(&old.closure.root, "comparison", None, reason);
            return report(ctx, &old, &new, None, None, &[open], false);
        }
    };
    let result = match replay {
        Some(path) => {
            let cert = match Certificate::read(path, old.id, new.id) { Ok(c) => c, Err(e) => return reject(&e) };
            match pair.verify(&cert) {
                Ok(()) => {}
                Err(VerifyError::Rejected(reason)) => return reject(&reason),
                Err(VerifyError::Inconclusive(open)) => return report(ctx, &old, &new, Some(&pair), None, &open, false),
            }
            cert
        }
        None => {
            let cert = match pair.issue() {
                Ok(c) => c,
                Err(open) => return report(ctx, &old, &new, Some(&pair), None, &open, false),
            };
            if let Err(error) = pair.verify(&cert) {
                let open = match error {
                    VerifyError::Rejected(reason) => vec![Open::at(&old.closure.root, "certificate replay", None, reason)],
                    VerifyError::Inconclusive(open) => open,
                };
                return report(ctx, &old, &new, Some(&pair), None, &open, false);
            }
            let default = ctx.root.join(DEFAULT_DIR);
            if let Err(e) = cert.publish(cert_dir.unwrap_or(&default), old.id, new.id) {
                ctx.reporter.diagnostic(&Diagnostic::error(codes::PUBLISH, Span::DUMMY,
                    format!("cannot publish compatibility certificate: {e}")), &empty);
                return INFRASTRUCTURE;
            }
            cert
        }
    };
    report(ctx, &old, &new, Some(&pair), Some(&result), &[], replay.is_some())
}
