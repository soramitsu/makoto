//! Tool output: human-readable lines naming the component that acts, or one JSON object per
//! line with `--message-format json` (schema `makoto.kamotsu.message.v0`, documented in
//! `crates/kamotsu/NOTES.md`).
//!
//! Wording follows `kotowari/00-charter.md` §3: trusted steps are "generated", Saniwa
//! "accepted" evidence, and nothing is called verified or validated that was not.

mod classroom;
mod goals;

pub(crate) use goals::GoalHints;
use makoto_base::{Diagnostic, Diagnostics, Severity, SourceMap};
use serde_json::{json, Value};
use std::io::Write;
use std::sync::Mutex;

/// The JSON message schema identifier.
pub const SCHEMA: &str = "makoto.kamotsu.message.v0";

/// Where messages go.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Format {
    Human,
    Json,
}

/// A sink for tool output. Human status lines and diagnostics go to standard error, results
/// to standard output; JSON messages go to standard output, except when `json_to_stderr` is
/// set (`kamotsu run`, whose standard output is the program's).
pub struct Reporter {
    format: Format,
    json_to_stderr: bool,
    quiet: bool,
    classroom: bool,
    lock: Mutex<()>,
    errors: Mutex<usize>,
    first_error: Mutex<Option<String>>,
}

impl Reporter {
    pub fn new(format: Format) -> Reporter {
        Reporter { format, json_to_stderr: false, quiet: false, classroom: false, lock: Mutex::new(()), errors: Mutex::new(0), first_error: Mutex::new(None) }
    }

    /// A reporter that prints nothing (library callers and tests).
    pub fn silent() -> Reporter {
        Reporter { quiet: true, ..Reporter::new(Format::Human) }
    }

    /// Keep the original diagnostic and attach a short lesson as a note.
    pub fn with_classroom(mut self, enabled: bool) -> Reporter {
        self.classroom = enabled;
        self
    }

    pub fn with_json_on_stderr(mut self) -> Reporter {
        self.json_to_stderr = true;
        self
    }

    pub fn format(&self) -> Format {
        self.format
    }

    /// The number of error diagnostics reported so far.
    pub fn error_count(&self) -> usize {
        self.errors.lock().map(|g| *g).unwrap_or(0)
    }

    /// The code and message of the first error, also from a silent reporter.
    pub(crate) fn first_error(&self) -> Option<String> {
        self.first_error.lock().ok().and_then(|e| e.clone())
    }

    fn write_json(&self, mut v: Value) -> std::io::Result<()> {
        if self.quiet {
            return Ok(());
        }
        v["schema"] = json!(SCHEMA);
        let line = makoto_base::to_canonical(&v).unwrap_or_else(|_| v.to_string());
        let _g = self.lock.lock();
        if self.json_to_stderr {
            writeln!(std::io::stderr(), "{line}")
        } else {
            writeln!(std::io::stdout(), "{line}")
        }
    }

    fn emit_json(&self, v: Value) {
        let _ = self.write_json(v);
    }

    /// `   Component  message` — a step a component performed.
    pub fn status(&self, component: &str, message: impl AsRef<str>) {
        match self.format {
            Format::Json => self.emit_json(json!({ "kind": "status", "component": component, "message": message.as_ref() })),
            Format::Human => {
                if self.quiet {
                    return;
                }
                let _g = self.lock.lock();
                let _ = writeln!(std::io::stderr(), "{component:>12}  {}", message.as_ref());
            }
        }
    }

    /// Chapter 05 §11.5. Call only after publication or full acceptance, with
    /// the fields derived locally from the checked program and the recipe.
    pub(crate) fn services_assurance(&self, certificate: &ofuda::ofuda::Ofuda, program: &makoto_core::Program) {
        let Some(services) = &certificate.services else { return };
        self.status("Kotowari", format!(
            "{} checked against its specification at stage {} under the trusted base and assumptions recorded in the Ofuda.",
            certificate.package.name, certificate.stage.as_str(),
        ));
        self.status("Kotowari", format!(
            "The trusted base includes the front end, monomorphiser, closure conversion, drop elaboration, Ukehi rules {}, proof checker and intrinsic contracts.",
            certificate.toolchain.ukehi_rules,
        ));
        if certificate.toolchain.saniwa_profile == crate::native_proof::PROFILE_5 {
            self.status("Kotowari", "Closed test assertions also trust the Core interpreter and specification evaluator.");
        }
        let models = program.fns.iter().filter(|f|
            matches!(f.contract_cases.as_slice(), [pin] if pin.starts_with("model:"))
        ).count();
        if models > 0 {
            self.status("Kotowari", format!(
                "Checked {models} pure contract models by definition identity. Their use also trusts Core normalization, the interpreter, contract propagation and ground evaluation."
            ));
        }
        let equations = program.fns.iter().map(|f| f.contract_cases.len()).sum::<usize>() - models;
        if equations > 0 {
            let functions = program.fns.iter().filter(|f| !f.contract_cases.is_empty()).count() - models;
            self.status("Kotowari", format!(
                "Finite contracts checked {equations} equations on {functions} functions. They also trust the Core interpreter, contract propagation and ground evaluator."
            ));
        }
        if let Some(runtime) = &services.runtime {
            let ids: Vec<_> = runtime.components.iter().map(|c| c.id.as_str()).collect();
            if !ids.is_empty() {
                self.status("Kotowari", format!("Trusted runtime components include {}.", ids.join(", ")));
            }
        }
        for entry in &certificate.entry_points {
            if services.partial.contains(entry) {
                self.status("Kotowari", format!("Entry point {entry} is partially correct: termination not proved."));
            }
        }
    }

    pub fn diagnostic(&self, d: &Diagnostic, map: &SourceMap) {
        if self.classroom {
            if let Some(note) = classroom::source(&d.code) {
                return self.emit_diagnostic(&classroom::explain(d.clone(), note), map);
            }
        }
        self.emit_diagnostic(d, map);
    }

    fn emit_diagnostic(&self, d: &Diagnostic, map: &SourceMap) {
        if d.severity == Severity::Error {
            if let Ok(mut n) = self.errors.lock() {
                *n += 1;
            }
            if let Ok(mut first) = self.first_error.lock() {
                first.get_or_insert_with(|| format!("{}: {}", d.code, d.message));
            }
        }
        match self.format {
            Format::Json => {
                let mut v = d.to_json(map);
                v["kind"] = json!("diagnostic");
                self.emit_json(v);
            }
            Format::Human => {
                if self.quiet {
                    return;
                }
                let _g = self.lock.lock();
                let _ = write!(std::io::stderr(), "{}", d.render(map));
            }
        }
    }

    pub fn diagnostics(&self, ds: &Diagnostics, map: &SourceMap) {
        for d in ds.iter() {
            self.diagnostic(d, map);
        }
    }

    /// Plain text for the user (standard output); in JSON mode a `text` message.
    pub fn text(&self, text: impl AsRef<str>) {
        let _ = self.try_text(text);
    }

    /// Stream output whose producer can stop when the reader closes its pipe.
    pub(crate) fn try_text(&self, text: impl AsRef<str>) -> std::io::Result<()> {
        match self.format {
            Format::Json => self.write_json(json!({ "kind": "text", "text": text.as_ref() })),
            Format::Human => {
                if self.quiet {
                    return Ok(());
                }
                let _g = self.lock.lock();
                write!(std::io::stdout(), "{}", text.as_ref())
            }
        }
    }

    /// A machine-readable record (JSON mode only): `kind` plus the given fields.
    pub fn record(&self, kind: &str, fields: Value) {
        let _ = self.try_record(kind, fields);
    }

    pub(crate) fn try_record(&self, kind: &str, mut fields: Value) -> std::io::Result<()> {
        if self.format == Format::Json {
            fields["kind"] = json!(kind);
            self.write_json(fields)
        } else {
            Ok(())
        }
    }
}
