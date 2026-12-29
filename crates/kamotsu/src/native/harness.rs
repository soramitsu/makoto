//! `kamotsu test --native` (`kotowari/05-toolchain.md` §8): each `#[test]` and each `example`
//! is also run through the back end and compared with the interpreter.
//!
//! Each case gets a Core function calling the test or example and printing the result
//! and final mutable referents after a marker. Compile them together in checked mode,
//! then launch a fresh process for each case. Faults and output stay local to that case.
//!
//! Comparison, as ch. 05 §8 requires: on a normal return, the output bytes, the result and
//! every final `&mut` referent (the interpreter's values rendered in the same format); on a
//! fault, the output prefix and the originating fault identity (the checked build's status
//! and the first token of its fault record). Postconditions are evaluated on the native
//! observations by establishing that they *equal* the interpreter's, whose contract checks
//! ran on exactly those values.

use crate::codes;
use crate::compiler::VerifiedPackage;
use crate::report::Reporter;
use makoto_base::{Diagnostic, Diagnostics, Span};
use makoto_core::*;
use makoto_cgen::recipe::Sanitizer;
use makoto_interp::{ExamplesReport, Outcome, Run, SpecValue, TestsReport, Value};
use makoto_validate::build as b;
use serde_json::json;
use std::path::Path;

/// The marker printed before the observations.
pub const MARKER: &[u8] = b"\n#makoto-observations";

/// Run every test and example natively and compare; returns the number of disagreements.
/// Fails (with diagnostics) when the native tool environment is unavailable, and in a
/// sanitizer mode when a case was skipped or the suite is empty (ch. 05 §11.3).
pub(crate) fn compare(
    verified: &VerifiedPackage<'_>,
    tests: &TestsReport,
    examples: &ExamplesReport,
    work: &Path,
    r: &Reporter,
    sanitizer: Option<Sanitizer>,
    world: Option<makoto_cgen::TestWorld<'_>>,
) -> Result<usize, Diagnostics> {
    match compare_cases(verified, tests, examples, work, r, sanitizer, world)? {
        (_, Some(incomplete)) => Err(incomplete),
        (disagreements, None) => Ok(disagreements),
    }
}

/// [`compare`], with the sanitizer refusal for a skipped case or an empty suite returned
/// beside the number of disagreements instead of in place of it: every case that has a
/// native harness has run by then, so a caller can run the next instrumented build before
/// refusing (`kamotsu test --native --sanitize` runs ThreadSanitizer after an incomplete
/// AddressSanitizer pass).
pub(crate) fn compare_cases(
    verified: &VerifiedPackage<'_>,
    tests: &TestsReport,
    examples: &ExamplesReport,
    work: &Path,
    r: &Reporter,
    sanitizer: Option<Sanitizer>,
    world: Option<makoto_cgen::TestWorld<'_>>,
) -> Result<(usize, Option<Diagnostics>), Diagnostics> {
    let mode = match sanitizer {
        Some(Sanitizer::Address) => "asan",
        Some(Sanitizer::Thread) => "tsan",
        None => "native",
    };
    let recipe = crate::native::recipe()?;
    let pkg = verified.package();
    let p = verified.program();
    let mut disagreements = 0;
    let mut agreed = 0;
    let mut skipped = 0;
    // Other test invocations can use the same package while clang is running.
    let directory = super::WorkDir::create(work)
        .map_err(|e| crate::prove::one(codes::IO, format!("cannot create native test directory: {e}")))?;
    let work = directory.path();
    // One record per test and per example, run natively or not: `passed` only when the native
    // execution agrees with the interpreter's; `skipped` when it was not run natively (`K0506`,
    // never counted as agreeing).
    let record = |kind: &str, name: &str, passed: bool, skipped: bool| {
        r.record(kind, json!({ "name": name, "mode": mode, "passed": passed, "skipped": skipped }));
    };
    let mut cases = Vec::new();
    let mut runs = Vec::new();
    let mut suite = p.clone();
    for t in &tests.tests {
        let name = t.name.to_string();
        let harness = match test_harness(p, t.func) {
            Ok(h) => h,
            Err(why) => {
                skipped += 1;
                r.diagnostic(&Diagnostic::warning(codes::NATIVE_SKIPPED, p.func(t.func).span, format!("test `{name}` not run natively: {why}")), &pkg.map);
                record("test", &name, false, true);
                continue;
            }
        };
        cases.push(harness);
        runs.push(("test", name, p.func(t.func).span, &t.run, Vec::new()));
    }
    for e in &examples.examples {
        let ex = &p.examples[e.index];
        let name = e.name.to_string();
        let Some(run) = &e.run else {
            skipped += 1;
            r.diagnostic(&Diagnostic::warning(codes::NATIVE_SKIPPED, ex.span, format!("example `{name}` not run natively: the interpreter did not run it (its arguments are not executable values)")), &pkg.map);
            record("example", &name, false, true);
            continue;
        };
        let built = observed_example_harness(&mut suite, ex, &e.inputs, Some(run));
        let (harness, observed) = match built {
            Ok(h) => h,
            Err(why) => {
                skipped += 1;
                r.diagnostic(&Diagnostic::warning(codes::NATIVE_SKIPPED, ex.span, format!("example `{name}` not run natively: {why}")), &pkg.map);
                record("example", &name, false, true);
                continue;
            }
        };
        cases.push(harness);
        runs.push(("example", name, ex.span, run, observed));
    }
    if !cases.is_empty() {
        let ids = insert_cases(&mut suite, cases);
        let runtime = crate::compiler::runtime_of(verified.package());
        if sanitizer.is_some() {
            r.status("Native", format!("running {mode} instrumentation"));
        }
        let needs = makoto_cgen::HostNeeds::of_program(&suite);
        let built = if sanitizer.is_some() || (world.is_some() && needs.runtime()) {
            let libraries = super::host_libraries(needs)?;
            makoto_cgen::check_target(&suite, recipe.target())?;
            makoto_cgen::recipe::build_checked_suite_with_world(&suite, &ids, &runtime, &recipe, &libraries, work, sanitizer, world)?
        } else {
            super::build_checked_with(&suite, &ids, &runtime, &recipe, work)?
        };
        for (index, (kind, name, span, run, observed)) in runs.iter().enumerate() {
            if let Some(why) = judge_execution(&built.path, index, work, run, observed, sanitizer)? {
                disagreements += 1;
                r.diagnostic(&Diagnostic::error(codes::NATIVE_DISAGREES, *span, format!("{kind} `{name}`: the native execution disagrees with the interpreter")).with_note(why), &pkg.map);
                record(kind, name, false, false);
            } else {
                agreed += 1;
                r.status("Native", format!("{kind} {name} ... agrees with the interpreter"));
                record(kind, name, true, false);
            }
        }
    }
    r.status("Native", format!("{agreed} agree with the interpreter, {disagreements} disagree, {skipped} not run natively (checked builds; native code generated by the trusted back end, stage S0)"));
    let incomplete = (sanitizer.is_some() && (skipped != 0 || runs.is_empty()))
        .then(|| crate::prove::one(codes::NATIVE_UNAVAILABLE, format!("{mode} requires a nonempty suite with a native harness for every case")));
    Ok((disagreements, incomplete))
}

// The 0.2 intrinsic records must follow all user functions. Move the trailing
// records once per suite, preserving every source function ID and fault site.
fn insert_cases(p: &mut Program, cases: Vec<Func>) -> Vec<FnId> {
    let first = p.fns.iter().rposition(|f| f.intrinsic.is_none()).map_or(b::INTRINSICS.len(), |last| last + 1);
    let mut tail: Vec<_> = p.fns.split_off(first).into_iter().enumerate().collect();
    let ids = cases.into_iter().map(|f| append_case(p, f)).collect();
    if !tail.is_empty() {
        // Argument setup can require additional heap specializations. Sort
        // them with existing records and remap both source and setup calls.
        tail.sort_by(|(_, left), (_, right)| left.name.name.cmp(&right.name.name));
        let mut indices = vec![FnId(0); tail.len()];
        for (new, (old, _)) in tail.iter().enumerate() {
            indices[*old] = FnId((p.fns.len() + new) as u32);
        }
        let remap = |id: FnId| if id.index() < first { id } else { indices[id.index() - first] };
        p.entry = p.entry.map(remap);
        for example in &mut p.examples {
            example.callee = remap(example.callee);
        }
        for f in &mut p.fns {
            if let Some(body) = &mut f.body {
                makoto_front::rewrite_calls(body, &remap);
            }
        }
        p.fns.extend(tail.into_iter().map(|(_, f)| f));
    }
    ids
}

fn append_case(p: &mut Program, mut f: Func) -> FnId {
    let id = FnId(p.fns.len() as u32);
    let mut n = id.0;
    loop {
        f.name = QName::new("main", &format!("harness_{n}"));
        if !p.fns.iter().any(|other| other.name == f.name) { break; }
        n += 1;
    }
    p.fns.push(f);
    id
}

/// Compare one fresh process with the interpreter, including each mutable referent.
#[cfg(all(test, target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64")))]
fn judge(binary: &Path, index: usize, work: &Path, run: &Run, observed: &[usize]) -> Result<Option<String>, Diagnostics> {
    judge_execution(binary, index, work, run, observed, None)
}

fn judge_execution(binary: &Path, index: usize, work: &Path, run: &Run, observed: &[usize], sanitizer: Option<Sanitizer>) -> Result<Option<String>, Diagnostics> {
    let mut command = std::process::Command::new(binary);
    command.arg(index.to_string()).current_dir(work).env_clear();
    if let Some(san) = sanitizer {
        // The test environment has no PATH. Keep the raw addresses in reports instead
        // of invoking a symbolizer. Any finding still stops the process.
        let key = match san {
            Sanitizer::Address => "ASAN_OPTIONS",
            Sanitizer::Thread => "TSAN_OPTIONS",
        };
        command.env(key, "symbolize=0:halt_on_error=1");
    }
    let out = command.output()
        .map_err(|e| crate::prove::one(codes::IO, format!("cannot run the native harness: {e}")))?;
    let status = out.status.code();
    Ok(match &run.outcome {
        Outcome::Returned(v) => {
            let mut expected = run.output.clone();
            expected.extend_from_slice(MARKER);
            expected.extend_from_slice(b" result=");
            render(v, &mut expected);
            for (k, i) in observed.iter().enumerate() {
                expected.extend_from_slice(format!(" ref{k}=").as_bytes());
                match run.referents.get(*i).and_then(|x| x.as_ref()) {
                    Some(x) => render(x, &mut expected),
                    None => expected.extend_from_slice(b"?"),
                }
            }
            if status != Some(0) || out.stderr != run.stderr {
                Some(format!("the interpreter returned normally; the native run ended with status {status:?} and stderr {:?}", String::from_utf8_lossy(&out.stderr)))
            } else if out.stdout != expected {
                Some(format!(
                    "observations differ:\n  interpreter: {:?}\n  native:      {:?}",
                    String::from_utf8_lossy(&expected),
                    String::from_utf8_lossy(&out.stdout)
                ))
            } else {
                None
            }
        }
        Outcome::Fault(f) => {
            let want = crate::commands::run::fault_status(f.class);
            let Some(record) = out.stderr.strip_prefix(run.stderr.as_slice()) else {
                return Ok(Some("stderr before the fault differs".into()));
            };
            let id = String::from_utf8_lossy(record).split_whitespace().next().unwrap_or("").to_string();
            if status != Some(want) || id != f.id() {
                Some(format!("the interpreter faulted with `{}`; the native run ended with status {status:?} and fault record `{id}`", f.id()))
            } else if out.stdout != run.output {
                Some(format!(
                    "output before the fault differs:\n  interpreter: {:?}\n  native:      {:?}",
                    String::from_utf8_lossy(&run.output),
                    String::from_utf8_lossy(&out.stdout)
                ))
            } else {
                None
            }
        }
        Outcome::ResourceLimit(l) => Some(format!("the interpreter stopped on a resource limit ({l}); nothing to compare")),
        Outcome::Inconclusive(m) => Some(format!("the interpreter reached no verdict ({m}); nothing to compare")),
    })
}

/// The observation format: integers in decimal, Booleans `true`/`false`, `()`, enums `v<k>`,
/// `None` / `Some(x)`, arrays `[x,y]`, structs `{x,y}`.
///
/// [0.2] (provisional, owned by the native-harness lane): payload variants `v<k>(x,y)`,
/// `Vec`s as arrays, `Box` and `Shared` as their payload, cells and tasks as `<mutex>`,
/// `<atomic>` and `<task>`.
pub fn render(v: &Value, out: &mut Vec<u8>) {
    match v {
        Value::Unit => out.extend_from_slice(b"()"),
        Value::Bool(b) => out.extend_from_slice(if *b { b"true" } else { b"false" }),
        Value::Int(x, _) => out.extend_from_slice(x.to_string().as_bytes()),
        Value::Big(x, _) | Value::BigInt(x, _) => out.extend_from_slice(x.to_string().as_bytes()),
        Value::Enum(_, k) => out.extend_from_slice(format!("v{k}").as_bytes()),
        Value::Variant(_, k, xs) => {
            out.extend_from_slice(format!("v{k}(").as_bytes());
            for (i, x) in xs.iter().enumerate() {
                if i > 0 {
                    out.push(b',');
                }
                render(x, out);
            }
            out.push(b')');
        }
        Value::Vec(xs, _) => render(&Value::Array(xs.clone()), out),
        Value::Box(x) => render(x, out),
        Value::Shared(x) => render(x, out),
        Value::Mutex(_) => out.extend_from_slice(b"<mutex>"),
        Value::Atomic(_) => out.extend_from_slice(b"<atomic>"),
        Value::Task(_) => out.extend_from_slice(b"<task>"),
        Value::Option(None) => out.extend_from_slice(b"None"),
        Value::Option(Some(x)) => {
            out.extend_from_slice(b"Some(");
            render(x, out);
            out.push(b')');
        }
        Value::Array(xs) | Value::Struct(_, xs) => {
            let (open, close) = if matches!(v, Value::Array(_)) { (b'[', b']') } else { (b'{', b'}') };
            out.push(open);
            for (i, x) in xs.iter().enumerate() {
                if i > 0 {
                    out.push(b',');
                }
                render(x, out);
            }
            out.push(close);
        }
    }
}

/// Generates the harness entry point.
struct Gen<'p> {
    p: &'p Program,
    // Finite shape for observing recursive owners. Actual bytes and tags
    // always come from the checked program.
    observed: Option<&'p Run>,
    locals: Vec<LocalDecl>,
    effects: Vec<Effect>,
    // Commit new records only once the whole case can run. An unused
    // specialization would invalidate the rest of the suite (E0925).
    records: Vec<Func>,
}

mod boxes;
mod detached;
mod vectors;

fn stmt(kind: StmtKind) -> Stmt {
    Stmt { kind, site: Site(0), span: Span::DUMMY }
}

impl<'p> Gen<'p> {
    fn new(p: &'p Program) -> Self {
        Gen { p, observed: None, locals: Vec::new(), effects: vec![Effect::Io], records: Vec::new() }
    }

    fn local(&mut self, ty: Ty, mutable: bool) -> LocalId {
        let n = self.locals.len() as u32;
        // Temporaries are immutable in Core; mutable harness storage is a named local.
        let origin = if mutable { LocalOrigin::Source { name: format!("harness_arg{n}"), shadow: 0 } } else { LocalOrigin::Temp(n) };
        self.locals.push(LocalDecl { origin, ty, ghost: false, mutable, span: Span::DUMMY });
        LocalId(n)
    }

    fn print(&mut self, out: &mut Vec<Stmt>, which: Intrinsic, arg: Option<Operand>) {
        let args = arg.map(|a| vec![Arg::Value(a)]).unwrap_or_default();
        let id = if matches!(which, Intrinsic::PrintBigInt | Intrinsic::PrintBigUint) {
            // The two 0.2 printers have optional, program-specific slots.
            let slot = self.p.fns.iter().chain(&self.records).position(|f| f.intrinsic == Some(which));
            FnId(slot.unwrap_or_else(|| {
                self.records.push(b::intrinsic_func(which));
                self.p.fns.len() + self.records.len() - 1
            }) as u32)
        } else {
            b::intrinsic_id(which)
        };
        out.push(stmt(StmtKind::Call { dst: None, callee: Callee::Fn(id), args, ghost_args: Vec::new() }));
    }

    fn text(&mut self, out: &mut Vec<Stmt>, s: &str) {
        self.print(out, Intrinsic::PrintStr, Some(Operand::Const(ConstVal::Bytes(s.as_bytes().to_vec()))));
    }

    /// The construction temporary has exactly one consumer. Ownership flows
    /// into the enclosing value even when the final argument is borrowed.
    fn consume(&self, local: LocalId) -> Operand {
        if makoto_validate::validate::is_copy(self.p, &self.locals[local.index()].ty) {
            Operand::Copy(local)
        } else {
            Operand::Move(local)
        }
    }

    /// Initialize a fresh local of type `t` with `v`.
    fn value(&mut self, out: &mut Vec<Stmt>, v: &Value, t: &Ty, mutable: bool) -> Result<LocalId, String> {
        let base = t.base(self.p).clone();
        let rv = match (v, &base) {
            (Value::Unit, Ty::Unit) => Rvalue::Use(Operand::Const(ConstVal::Unit)),
            (Value::Bool(x), Ty::Bool) => Rvalue::Use(Operand::Const(ConstVal::Bool(*x))),
            (Value::Int(x, it), Ty::Int(bt)) if it == bt => Rvalue::Use(Operand::Const(ConstVal::int(*x, *it))),
            (Value::BigInt(x, unsigned), t) if t == &Ty::big(*unsigned) => Rvalue::Use(Operand::Const(ConstVal::big_int(x, *unsigned))),
            // A `u128` of 2^127 or more (the interpreter holds it outside `i128`), as an exact
            // literal: ConstVal carries the decimal text.
            (Value::Big(x, it), Ty::Int(bt)) if it == bt && it.contains_big(x) => Rvalue::Use(b::cint_big(x, *it)),
            (Value::Enum(id, k), Ty::Enum(_)) => Rvalue::Variant { ty: *id, index: *k, fields: Vec::new() },
            (Value::Variant(id, k, xs), Ty::Enum(declared)) if id == declared => {
                let TypeDef::Enum(e) = self.p.ty(*id) else { return Err("not an enum".into()) };
                if *k as usize >= e.variants.len() || e.payload(*k).len() != xs.len() {
                    return Err("invalid enum argument payload".into());
                }
                let mut fields = Vec::new();
                for (x, ty) in xs.iter().zip(e.payload(*k)) {
                    let l = self.value(out, x, ty, false)?;
                    fields.push(self.consume(l));
                }
                Rvalue::Variant { ty: *id, index: *k, fields }
            }
            (Value::Vec(xs, cap), Ty::Vec(elem)) if *cap == xs.len() as u64 => {
                return self.vector(out, elem, xs, mutable);
            }
            (Value::Box(x), Ty::Box(elem)) => return self.boxed(out, elem, x, mutable),
            (Value::Option(None), Ty::Option(_)) => Rvalue::None,
            (Value::Option(Some(x)), Ty::Option(e)) => {
                let l = self.value(out, x, e, false)?;
                Rvalue::Some(self.consume(l))
            }
            (Value::Array(xs), Ty::Array(e, _) | Ty::Slice(e)) => {
                if let Some(first) = xs.first().filter(|first| makoto_validate::validate::is_copy(self.p, e) && xs.iter().all(|x| x == *first)) {
                    let l = self.value(out, first, e, false)?;
                    Rvalue::Repeat { elem: Operand::Copy(l), len: xs.len() as u32 }
                } else {
                    let mut ops = Vec::new();
                    for x in xs {
                        let l = self.value(out, x, e, false)?;
                        ops.push(self.consume(l));
                    }
                    Rvalue::Array(ops)
                }
            }
            (Value::Struct(id, xs), Ty::Struct(declared)) if id == declared => {
                let TypeDef::Struct(s) = self.p.ty(*id) else { return Err("not a struct".into()) };
                if s.linear { return Err("cannot manufacture a linear resource in an example".into()); }
                if s.fields.len() != xs.len() { return Err("invalid struct argument".into()); }
                let tys: Vec<Ty> = s.fields.iter().map(|f| f.ty.clone()).collect();
                let mut ops = Vec::new();
                for (x, ft) in xs.iter().zip(&tys) {
                    let l = self.value(out, x, ft, false)?;
                    ops.push(self.consume(l));
                }
                Rvalue::Struct { ty: *id, fields: ops }
            }
            _ => return Err(format!("a value of an unsupported shape for type {}", t.display(self.p))),
        };
        // The storage type: a slice argument is held in an array of its length.
        let storage = match (&base, v) {
            (Ty::Slice(e), Value::Array(xs)) => Ty::Array(e.clone(), xs.len() as u32),
            _ => base.clone(),
        };
        let typed = matches!(t, Ty::Refined(_)) && !matches!(base, Ty::Slice(_));
        let l = self.local(storage.clone(), mutable && !typed);
        out.push(stmt(StmtKind::Let { dst: l, rv }));
        if typed {
            let r = self.local(t.clone(), mutable);
            out.push(stmt(StmtKind::Let { dst: r, rv: Rvalue::Coerce(self.consume(l)) }));
            return Ok(r);
        }
        Ok(l)
    }

    /// Print the value at `place` (of type `t`) in the observation format.
    fn observe(&mut self, out: &mut Vec<Stmt>, place: Place, t: &Ty) -> Result<(), String> {
        let base = t.base(self.p).clone();
        match &base {
            Ty::Unit => self.text(out, "()"),
            Ty::Box(elem) => self.observe_box(out, place, elem)?,
            Ty::Bool => {
                let l = self.local(Ty::Bool, false);
                out.push(stmt(StmtKind::Let { dst: l, rv: Rvalue::Load(place) }));
                self.print(out, Intrinsic::PrintBool, Some(Operand::Copy(l)));
            }
            Ty::BigInt | Ty::BigUint => {
                let l = self.local(t.clone(), false);
                out.push(stmt(StmtKind::Let { dst: l, rv: Rvalue::Load(place) }));
                let x = if t == &base {
                    l
                } else {
                    let w = self.local(base.clone(), false);
                    out.push(stmt(StmtKind::Let { dst: w, rv: Rvalue::Coerce(Operand::Copy(l)) }));
                    w
                };
                let which = if base == Ty::BigUint { Intrinsic::PrintBigUint } else { Intrinsic::PrintBigInt };
                self.print(out, which, Some(Operand::Copy(x)));
            }
            Ty::Int(it) => {
                let l = self.local(t.clone(), false);
                out.push(stmt(StmtKind::Let { dst: l, rv: Rvalue::Load(place) }));
                let plain = if matches!(t, Ty::Refined(_)) {
                    let w = self.local(Ty::Int(*it), false);
                    out.push(stmt(StmtKind::Let { dst: w, rv: Rvalue::Coerce(Operand::Copy(l)) }));
                    w
                } else {
                    l
                };
                if matches!(it, IntTy::U128 | IntTy::I128) {
                    // The console intrinsics print at most 64 bits; a checked cast to them
                    // faults on a value above `u64::MAX` (or outside `i64`).
                    self.print_wide(out, plain, *it);
                    return Ok(());
                }
                let (to, which) = if it.signed() { (IntTy::I64, Intrinsic::PrintInt) } else { (IntTy::U64, Intrinsic::PrintUint) };
                let wide = if *it == to {
                    plain
                } else {
                    let w = self.local(Ty::Int(to), false);
                    out.push(stmt(StmtKind::Let { dst: w, rv: Rvalue::Cast { arg: Operand::Copy(plain), to, wrapping: false } }));
                    w
                };
                self.print(out, which, Some(Operand::Copy(wide)));
            }
            Ty::Enum(id) => {
                let TypeDef::Enum(e) = self.p.ty(*id) else { return Err("not an enum".into()) };
                let n = e.variants.len();
                if e.has_payloads() {
                    // Read the tag and visit only the live fields. The enclosing
                    // owner stays in place until all observations are complete.
                    let tag = self.local(Ty::Int(IntTy::U32), false);
                    out.push(b::let_(tag, Rvalue::Tag(place.clone())));
                    let mut arms = Vec::new();
                    for k in 0..n as u32 {
                        let fields = e.payload(k);
                        let mut body = Vec::new();
                        self.text(&mut body, &format!("v{k}"));
                        if !fields.is_empty() {
                            body.push(stmt(StmtKind::VariantCheck { place: place.clone(), variant: k }));
                            self.text(&mut body, "(");
                            for (i, ty) in fields.iter().enumerate() {
                                if i != 0 { self.text(&mut body, ","); }
                                let mut field = place.clone();
                                field.proj.extend([Proj::Variant(k), Proj::Field(i as u32)]);
                                self.observe(&mut body, field, ty)?;
                            }
                            self.text(&mut body, ")");
                        }
                        arms.push(SwitchArm { pattern: Pattern::Int(k.to_string()), body });
                    }
                    // The checked backend emits the final arm unconditionally.
                    // An out-of-range tag must never render as a fieldless variant.
                    arms.push(SwitchArm { pattern: Pattern::Wildcard, body: vec![b::unreachable()] });
                    out.push(stmt(StmtKind::Switch { scrutinee: Operand::Copy(tag), arms }));
                    return Ok(());
                }
                let l = self.local(t.clone(), false);
                out.push(stmt(StmtKind::Let { dst: l, rv: Rvalue::Load(place) }));
                let mut arms = Vec::new();
                for k in 0..n {
                    let mut body = Vec::new();
                    self.text(&mut body, &format!("v{k}"));
                    arms.push(SwitchArm { pattern: Pattern::Variant(k as u32), body });
                }
                out.push(stmt(StmtKind::Switch { scrutinee: Operand::Copy(l), arms }));
            }
            Ty::Option(e) if !makoto_validate::validate::is_copy(self.p, e) => {
                let tag = self.local(Ty::Int(IntTy::U32), false);
                out.push(b::let_(tag, Rvalue::Tag(place.clone())));
                let mut none = Vec::new();
                self.text(&mut none, "None");
                let mut some = vec![stmt(StmtKind::VariantCheck { place: place.clone(), variant: 1 })];
                self.text(&mut some, "Some(");
                let mut field = place;
                field.proj.extend([Proj::Variant(1), Proj::Field(0)]);
                self.observe(&mut some, field, e)?;
                self.text(&mut some, ")");
                out.push(stmt(StmtKind::Switch {
                    scrutinee: Operand::Copy(tag),
                    arms: vec![SwitchArm { pattern: Pattern::Int("0".into()), body: none },
                               SwitchArm { pattern: Pattern::Wildcard, body: some }],
                }));
            }
            Ty::Option(e) => {
                let l = self.local(t.clone(), false);
                out.push(stmt(StmtKind::Let { dst: l, rv: Rvalue::Load(place) }));
                let payload = self.local((**e).clone(), false);
                let mut some = Vec::new();
                self.text(&mut some, "Some(");
                self.observe(&mut some, Place::local(payload), e)?;
                self.text(&mut some, ")");
                let mut none = Vec::new();
                self.text(&mut none, "None");
                out.push(stmt(StmtKind::Switch {
                    scrutinee: Operand::Copy(l),
                    arms: vec![SwitchArm { pattern: Pattern::Some(Some(payload)), body: some }, SwitchArm { pattern: Pattern::None, body: none }],
                }));
            }
            Ty::Array(e, _) | Ty::Vec(e) => {
                self.text(out, "[");
                // Keep generated code proportional to nesting depth even for full-size buffers.
                let ty = Ty::Int(IntTy::Usize);
                let i = self.local(ty.clone(), true);
                let more = self.local(Ty::Bool, false);
                let comma = self.local(Ty::Bool, false);
                let chk = self.local(ty.clone(), false);
                let next = self.local(ty.clone(), false);
                let k = |v| b::cint(v, IntTy::Usize);
                let bin = |op, rhs| Rvalue::Binary { op, lhs: Operand::Copy(i), rhs };
                out.push(b::let_(i, Rvalue::Use(k(0))));
                let (bound, bound_spec) = match &base {
                    Ty::Array(_, n) => (k(i128::from(*n)), b::s_int(i128::from(*n))),
                    _ => {
                        let len = self.local(ty.clone(), false);
                        out.push(b::let_(len, Rvalue::Len(place.clone())));
                        (Operand::Copy(len), b::s_lift(b::s_local(len, ty.clone())))
                    }
                };
                let head = vec![b::let_(more, bin(BinOp::Lt, bound))];
                let mut sep = Vec::new();
                self.text(&mut sep, ",");
                let mut body = vec![
                    b::let_(comma, bin(BinOp::Ne, k(0))),
                    stmt(StmtKind::If { cond: Operand::Copy(comma), then_block: sep, else_block: Vec::new() }),
                    stmt(StmtKind::BoundsCheck { dst: chk, index: Operand::Copy(i), place: place.clone() }),
                ];
                let mut elem = place;
                elem.proj.push(Proj::Index(chk));
                self.observe(&mut body, elem, e)?;
                body.push(b::let_(next, bin(BinOp::Add, k(1))));
                body.push(b::assign(Place::local(i), Operand::Copy(next)));
                let remaining = b::s_sub(bound_spec, b::s_lift(b::s_local(i, ty)));
                out.push(b::while_(head, Operand::Copy(more), vec![], vec![remaining], body));
                self.text(out, "]");
            }
            // The interpreter renders a shared mutex as an opaque <mutex>.
            // Reach this branch through the actual native tags and fields.
            // Retain and release the returned handle via the normal checked
            // heap operation. No lock, payload read, fabricated input or
            // additional reference survives the observation.
            Ty::Shared(inner) if self.observed.is_some() && matches!(inner.as_ref(), Ty::Mutex(_)) => {
                let held = self.local(base.clone(), false);
                let retain = self.heap(HeapOp::SharedClone, inner)?;
                out.push(b::call(Some(held), retain, vec![Arg::Shared(place)]));
                out.push(b::drop_(Place::local(held)));
                self.text(out, "<mutex>");
            }
            // Other present Shared values remain unsupported. If the
            // interpreter saw None, a native Some still has to disagree.
            Ty::Shared(_) if self.observed.is_some() => self.text(out, "<unexpected-shared>"),
            Ty::Struct(id) => {
                let TypeDef::Struct(s) = self.p.ty(*id) else { return Err("not a struct".into()) };
                if s.linear {
                    if self.observed.is_none() { return Err("a linear result needs an explicit consumer".into()); }
                    // A nested linear value is only admitted on an inactive
                    // branch. A checked native run reaching it must disagree.
                    if !place.proj.is_empty() {
                        self.text(out, "<unexpected-linear>");
                        return Ok(());
                    }
                }
                let tys: Vec<Ty> = s.fields.iter().map(|f| f.ty.clone()).collect();
                self.text(out, "{");
                for (i, ft) in tys.iter().enumerate() {
                    if i > 0 {
                        self.text(out, ",");
                    }
                    let mut f = place.clone();
                    f.proj.push(Proj::Field(i as u32));
                    self.observe(out, f, ft)?;
                }
                self.text(out, "}");
            }
            other => return Err(format!("cannot observe a value of type {}", other.display(self.p))),
        }
        Ok(())
    }

    /// Print the 128-bit integer in local `x` (of type `Int(it)`) in decimal, as [`render`]
    /// prints it: an optional `-`, then the magnitude without leading zeros. Straight-line
    /// code; every operation is in range, so the checked build cannot fault here.
    fn print_wide(&mut self, out: &mut Vec<Stmt>, x: LocalId, it: IntTy) {
        let wide = Ty::Int(IntTy::U128);
        if it != IntTy::I128 {
            self.print_u128(out, x);
            return;
        }
        let negative = self.local(Ty::Bool, false);
        out.push(b::let_(negative, Rvalue::Binary { op: BinOp::Lt, lhs: Operand::Copy(x), rhs: b::cint(0, IntTy::I128) }));
        // |x| of a negative x without overflow: -(x + 1) is at most i128::MAX, then + 1 in u128.
        let mut minus = Vec::new();
        self.text(&mut minus, "-");
        let up = self.local(Ty::Int(IntTy::I128), false);
        minus.push(b::let_(up, Rvalue::Binary { op: BinOp::Add, lhs: Operand::Copy(x), rhs: b::cint(1, IntTy::I128) }));
        let flipped = self.local(Ty::Int(IntTy::I128), false);
        minus.push(b::let_(flipped, Rvalue::Unary { op: UnOp::Neg, arg: Operand::Copy(up) }));
        let short = self.local(wide.clone(), false);
        minus.push(b::let_(short, Rvalue::Cast { arg: Operand::Copy(flipped), to: IntTy::U128, wrapping: false }));
        let magnitude = self.local(wide.clone(), false);
        minus.push(b::let_(magnitude, Rvalue::Binary { op: BinOp::Add, lhs: Operand::Copy(short), rhs: b::cint(1, IntTy::U128) }));
        self.print_u128(&mut minus, magnitude);
        let mut plus = Vec::new();
        let same = self.local(wide, false);
        plus.push(b::let_(same, Rvalue::Cast { arg: Operand::Copy(x), to: IntTy::U128, wrapping: false }));
        self.print_u128(&mut plus, same);
        out.push(stmt(StmtKind::If { cond: Operand::Copy(negative), then_block: minus, else_block: plus }));
    }

    /// Print the `u128` in local `x` in decimal. It is split into three base-10^19 digits
    /// `high` (at most 3), `middle` and `low`, each of which fits the `u64` that
    /// `print_uint` takes; a digit after the first printed one is padded to 19 places.
    fn print_u128(&mut self, out: &mut Vec<Stmt>, x: LocalId) {
        const BASE: i128 = 10_000_000_000_000_000_000;
        let wide = Ty::Int(IntTy::U128);
        let narrow = Ty::Int(IntTy::U64);
        let mut split = |g: &mut Self, op: BinOp, of: LocalId| {
            let l = g.local(wide.clone(), false);
            out.push(b::let_(l, Rvalue::Binary { op, lhs: Operand::Copy(of), rhs: b::cint(BASE, IntTy::U128) }));
            l
        };
        let low = split(self, BinOp::Rem, x);
        let rest = split(self, BinOp::Div, x);
        let middle = split(self, BinOp::Rem, rest);
        let high = split(self, BinOp::Div, rest);
        let [high, middle, low] = [high, middle, low].map(|d| {
            let l = self.local(narrow.clone(), false);
            out.push(b::let_(l, Rvalue::Cast { arg: Operand::Copy(d), to: IntTy::U64, wrapping: false }));
            l
        });
        // The zeros that pad a digit `d < 10^19` to 19 places: one for each 10^k (1 <= k <= 18)
        // above it. They are decided once and printed in whichever branch needs them.
        let mut below = |g: &mut Self, d: LocalId| {
            let mut flags = Vec::new();
            let mut power: i128 = 10;
            for _ in 1..=18 {
                let flag = g.local(Ty::Bool, false);
                out.push(b::let_(flag, Rvalue::Binary { op: BinOp::Lt, lhs: Operand::Copy(d), rhs: b::cint(power, IntTy::U64) }));
                flags.push(flag);
                power *= 10;
            }
            flags
        };
        let middle_zeros = below(self, middle);
        let low_zeros = below(self, low);
        let padded = |g: &mut Self, body: &mut Vec<Stmt>, zeros: &[LocalId], d: LocalId| {
            for &flag in zeros {
                let mut zero = Vec::new();
                g.text(&mut zero, "0");
                body.push(stmt(StmtKind::If { cond: Operand::Copy(flag), then_block: zero, else_block: Vec::new() }));
            }
            g.print(body, Intrinsic::PrintUint, Some(Operand::Copy(d)));
        };
        let has_high = self.local(Ty::Bool, false);
        out.push(b::let_(has_high, Rvalue::Binary { op: BinOp::Ne, lhs: Operand::Copy(high), rhs: b::cint(0, IntTy::U64) }));
        let has_middle = self.local(Ty::Bool, false);
        out.push(b::let_(has_middle, Rvalue::Binary { op: BinOp::Ne, lhs: Operand::Copy(middle), rhs: b::cint(0, IntTy::U64) }));
        let mut three = Vec::new();
        self.print(&mut three, Intrinsic::PrintUint, Some(Operand::Copy(high)));
        padded(self, &mut three, &middle_zeros, middle);
        padded(self, &mut three, &low_zeros, low);
        let mut two = Vec::new();
        self.print(&mut two, Intrinsic::PrintUint, Some(Operand::Copy(middle)));
        padded(self, &mut two, &low_zeros, low);
        let mut one = Vec::new();
        self.print(&mut one, Intrinsic::PrintUint, Some(Operand::Copy(low)));
        let below_high = vec![stmt(StmtKind::If { cond: Operand::Copy(has_middle), then_block: two, else_block: one })];
        out.push(stmt(StmtKind::If { cond: Operand::Copy(has_high), then_block: three, else_block: below_high }));
    }

    fn finish(self, mut body: Vec<Stmt>) -> Func {
        body.push(stmt(StmtKind::Return { value: None }));
        b::number_sites(&mut body);
        Func {
            name: QName::new("main", "harness"),
            public: false,
            test: false,
            inline_always: false,
            clear_registers: false,
            contract_cases: Vec::new(),
            params: Vec::new(),
            ret: Ty::Unit,
            locals: self.locals,
            requires: Vec::new(),
            ensures: Vec::new(),
            decreases: Vec::new(),
            effects: self.effects,
            body: Some(body),
            intrinsic: None,
            trait_contract: None,
            partial: false,
            span: Span::DUMMY,
        }
    }

    /// `result = f(args); print observations`.
    fn call_and_observe(&mut self, out: &mut Vec<Stmt>, f: FnId, args: Vec<Arg>, ghost: Vec<Spec>, refs: &[(LocalId, Ty)]) -> Result<(), String> {
        self.effects = Effect::union(&self.effects, &self.p.func(f).effects);
        let ret = self.p.func(f).ret.clone();
        let dst = (ret != Ty::Unit).then(|| self.local(ret.clone(), false));
        // Value arguments move to the callee. Only the borrowed argument
        // storage and return value can still belong to the harness.
        let owners: Vec<_> = args.iter().filter_map(|a| match a {
            Arg::Shared(pl) | Arg::Mut(pl) => Some(pl.local),
            _ => None,
        }).chain(dst).collect();
        out.push(stmt(StmtKind::Call { dst, callee: Callee::Fn(f), args, ghost_args: ghost }));
        self.text(out, std::str::from_utf8(MARKER).unwrap_or_default());
        self.text(out, " result=");
        match dst {
            Some(d) => self.observe(out, Place::local(d), &ret)?,
            None => self.text(out, "()"),
        }
        for (k, (l, t)) in refs.iter().enumerate() {
            self.text(out, &format!(" ref{k}="));
            self.observe(out, Place::local(*l), t)?;
        }
        for l in owners.into_iter().rev() {
            self.finish_owner(out, l)?;
        }
        Ok(())
    }
}

/// The harness of a `#[test]`: call it, then print its result.
fn test_harness(p: &Program, test: FnId) -> Result<Func, String> {
    if Some(test) == p.entry {
        return Err("the test is the entry point".into());
    }
    let mut g = Gen::new(p);
    let mut body = Vec::new();
    g.call_and_observe(&mut body, test, Vec::new(), Vec::new(), &[])?;
    Ok(g.finish(body))
}

#[cfg(test)]
fn example_harness(p: &mut Program, ex: &Example, inputs: &[SpecValue]) -> Result<(Func, Vec<usize>), String> {
    observed_example_harness(p, ex, inputs, None)
}

/// The harness of an `example`, and the parameter indices of its observed `&mut` referents.
fn observed_example_harness(p: &mut Program, ex: &Example, inputs: &[SpecValue], run: Option<&Run>) -> Result<(Func, Vec<usize>), String> {
    let f = p.func(ex.callee);
    if Some(ex.callee) == p.entry {
        return Err("the callee is the entry point".into());
    }
    let mut g = Gen::new(p);
    g.observed = run;
    if let Some(run) = run {
        detached::check_observations(p, ex, run)?;
    }
    let mut body = Vec::new();
    let mut args = Vec::new();
    let mut ghost = Vec::new();
    let mut refs = Vec::new();
    let mut observed = Vec::new();
    for (i, (prm, a)) in f.params.iter().zip(&ex.args).enumerate() {
        let ty = f.locals[prm.local.index()].ty.clone();
        if prm.mode == ParamMode::Ghost {
            ghost.push(a.before.clone());
            continue;
        }
        let sv = inputs.get(i).ok_or("missing evaluated example argument")?;
        let v = makoto_interp::to_exec(p, sv, &ty).ok_or("an argument does not fit its parameter's type")?;
        let l = g.argument(&mut body, &v, &ty, prm.mode, &ex.name.module, &a.before)?;
        let storage = g.locals[l.index()].ty.clone();
        match prm.mode {
            ParamMode::Value => args.push(Arg::Value(g.consume(l))),
            ParamMode::Ref => args.push(Arg::Shared(Place::local(l))),
            ParamMode::RefMut => {
                args.push(Arg::Mut(Place::local(l)));
                refs.push((l, storage));
                observed.push(i);
            }
            ParamMode::Ghost => {}
        }
    }
    g.call_and_observe(&mut body, ex.callee, args, ghost, &refs)?;
    let records = std::mem::take(&mut g.records);
    let case = g.finish(body);
    p.fns.extend(records);
    Ok((case, observed))
}

#[cfg(test)]
mod comparison_tests;

#[cfg(test)]
mod tests {
    use super::*;
    use makoto_interp::Interpreter;

    pub(super) fn program(src: &str, spec: &str) -> Program {
        let files: Vec<(&str, &[u8])> = vec![("src/main.mkt", b"mod m;\n\nfn main() {\n}\n"), ("src/m.mkt", src.as_bytes()), ("src/m.spec.mkt", spec.as_bytes())];
        makoto_front::check_package(&files, &makoto_front::Options { package: "p".into(), granted: None })
            .unwrap_or_else(|d| panic!("{:?}", d.iter().map(|x| x.message.clone()).collect::<Vec<_>>()))
            .program
    }

    #[test]
    fn observations_render_every_shape() {
        let mut out = Vec::new();
        let v = Value::Array(vec![Value::Int(-3, IntTy::I8), Value::Option(Some(Box::new(Value::Bool(true)))), Value::Option(None), Value::Unit, Value::Enum(TypeId(0), 2)]);
        render(&v, &mut out);
        assert_eq!(out, b"[-3,Some(true),None,(),v2]");
    }

    #[test]
    fn suite_preserves_source_ids_and_remaps_nested_heap_calls() {
        use makoto_front::{check_linked_package_as, LanguageProfile, Options};
        let source = br#"
            #[test]
            fn allocates() uses alloc {
                let mut v: Vec<u8> = vec_new();
                let reserved = vec_try_reserve(&mut v, 1);
                if reserved { vec_push(&mut v, 7); }
            }
            #[test]
            fn pure() {}
            fn main() {}
        "#;
        let mut p = check_linked_package_as(
            LanguageProfile::V0_2,
            &[("src/main.mkt", source)],
            &Options { package: "suite".into(), granted: None },
            &[],
        ).unwrap().program;
        let entry = p.entry;
        let cases = p.fns.iter().enumerate().filter(|(_, f)| f.test)
            .map(|(i, _)| test_harness(&p, FnId(i as u32)).unwrap()).collect();
        let ids = insert_cases(&mut p, cases);
        assert_eq!(p.entry, entry);
        assert_eq!(ids.len(), 2);
        assert_eq!(p.func(ids[0]).effects, [Effect::Io, Effect::Alloc]);
        assert_eq!(p.func(ids[1]).effects, [Effect::Io]);
        assert!(p.fns[ids[1].index() + 1..].iter().all(|f| f.intrinsic.is_some()));
        makoto_cgen::emit_test_suite(&p, &ids).unwrap();
        for id in ids {
            let run = Interpreter::new(&p).unwrap().run_function(id, &[], &[], &mut Vec::new()).unwrap();
            assert_eq!(run.outcome, Outcome::Returned(Value::Unit));
            assert_eq!(run.output, b"\n#makoto-observations result=()");
        }
    }

    #[test]
    fn example_harnesses_are_well_formed_and_observe_mut_referents() {
        let p = program(
            "pub fn put(a: &mut [u32], x: u32) -> Option<u32> {\n    if a.len() == 0 {\n        return None;\n    }\n    a[0] = x;\n    Some(x)\n}\n",
            "pub fn put(a: &mut [u32], x: u32) -> Option<u32>\n    ensures true;\n\nexample put([1, 2] => [7, 2], 7) == Some(7);\nexample put([] => [], 7) != Some(7);\n",
        );
        for report in Interpreter::new(&p).unwrap().run_examples(&mut Vec::new()).unwrap().examples {
            let mut suite = p.clone();
            let (h, observed) = example_harness(&mut suite, &p.examples[report.index], &report.inputs).expect("a harness");
            assert_eq!(observed, vec![0]);
            let id = append_case(&mut suite, h);
            makoto_cgen::emit_test_suite(&suite, &[id]).unwrap();
            assert!(makoto_cgen::emit_test_suite(&suite, &[]).is_err());
            assert!(makoto_cgen::emit_test_suite(&suite, &[FnId(u32::MAX)]).is_err());
        }
    }

    #[test]
    fn borrowed_refined_struct_moves_its_noncopy_initializer() {
        use makoto_front::{check_linked_package_as, LanguageProfile, Options};
        let spec = br#"
            pub struct Count { value: u8 } invariant |s| s.value <= 10
            pub fn reset(c: &mut Count) ensures c.value == 0;
            example reset(Count { value: 7 } => Count { value: 0 });
            example reset(Count { value: 7 } => Count { value: 1 }) != ();
        "#;
        let files: &[(&str, &[u8])] = &[
            ("src/main.mkt", b"mod m; fn main() {}"),
            ("src/m.spec.mkt", spec),
            ("src/m.mkt", b"pub fn reset(c: &mut Count) { c.value = 0; }"),
        ];
        let p = check_linked_package_as(
            LanguageProfile::V0_2, files, &Options { package: "suite".into(), granted: None }, &[],
        ).unwrap().program;
        let reports = Interpreter::new(&p).unwrap().run_examples(&mut Vec::new()).unwrap();
        assert_eq!(reports.examples.len(), 2);
        for report in reports.examples {
            let mut suite = p.clone();
            let (h, observed) = example_harness(&mut suite, &p.examples[report.index], &report.inputs).unwrap();
            assert_eq!(observed, [0]);
            let ids = insert_cases(&mut suite, vec![h]);
            makoto_cgen::emit_test_suite(&suite, &ids).unwrap();
        }
    }

    /// Regression: an example argument of `2^127` or more was refused (`K0506` "a value of an
    /// unsupported shape for type u128"), and a 128-bit result outside `u64` (`i64`) made the
    /// native run fault on the checked cast to `print_uint` (`print_int`), a false
    /// disagreement. Each harness must now emit, and print exactly what [`render`] prints for
    /// the interpreter's result: checked here by running the harness in the interpreter.
    #[test]
    fn wide_integers_are_passed_and_observed_exactly() {
        use makoto_front::{check_linked_package_as, LanguageProfile, Options};
        let u_max = u128::MAX.to_string();
        let cases_u = ["0", "5", "18446744073709551615", "18446744073709551616", "10000000000000000000", "10000000000000000001",
            "99999999999999999999", "100000000000000000000000000000000000000", "170141183460469231731687303715884105728", &u_max];
        let i_min = i128::MIN.to_string();
        let i_max = i128::MAX.to_string();
        let cases_i = ["0", "-1", "-9223372036854775809", "-10000000000000000000", "9223372036854775808", &i_min, &i_max];
        let mut spec = String::from(
            "pub fn same_u(a: u128) -> u128 ensures result == a;\n\
             pub fn same_i(a: i128) -> i128 ensures result == a;\n\
             pub fn add_amount(a: u128, b: u128) -> (bool, u128) ensures result.0 ==> result.1 as int == a as int + b as int;\n",
        );
        for x in cases_u {
            spec.push_str(&format!("example same_u({x}) == {x};\n"));
        }
        for x in cases_i {
            spec.push_str(&format!("example same_i({x}) == {x};\n"));
        }
        spec.push_str(&format!("example add_amount({u_max}, 1) == (false, 0);\n"));
        spec.push_str("example add_amount(170141183460469231731687303715884105728, 18446744073709551616) == (true, 170141183460469231750134047789593657344);\n");
        let source = b"pub fn same_u(a: u128) -> u128 { a }\n\
            pub fn same_i(a: i128) -> i128 { a }\n\
            pub fn add_amount(a: u128, b: u128) -> (bool, u128) { if a > u128::MAX - b { (false, 0) } else { (true, a + b) } }\n";
        let files: &[(&str, &[u8])] = &[("src/main.mkt", b"mod m; fn main() {}"), ("src/m.spec.mkt", spec.as_bytes()), ("src/m.mkt", source)];
        let p = check_linked_package_as(LanguageProfile::V0_2, files, &Options { package: "wide".into(), granted: None }, &[])
            .unwrap_or_else(|d| panic!("{:?}", d.iter().map(|x| x.message.clone()).collect::<Vec<_>>()))
            .program;
        let reports = Interpreter::new(&p).unwrap().run_examples(&mut Vec::new()).unwrap();
        assert_eq!(reports.examples.len(), cases_u.len() + cases_i.len() + 2);
        for report in reports.examples {
            let run = report.run.as_ref().expect("the interpreter ran the example");
            let Outcome::Returned(result) = &run.outcome else { panic!("{:?}", run.outcome) };
            let mut suite = p.clone();
            let (h, observed) = example_harness(&mut suite, &p.examples[report.index], &report.inputs)
                .unwrap_or_else(|why| panic!("example {}: {why}", report.index));
            assert!(observed.is_empty());
            let ids = insert_cases(&mut suite, vec![h]);
            makoto_cgen::emit_test_suite(&suite, &ids).unwrap();
            let mut expected = MARKER.to_vec();
            expected.extend_from_slice(b" result=");
            render(result, &mut expected);
            let harness = Interpreter::new(&suite).unwrap().run_function(ids[0], &[], &[], &mut Vec::new()).unwrap();
            assert_eq!(harness.outcome, Outcome::Returned(Value::Unit), "example {}", report.index);
            assert_eq!(String::from_utf8_lossy(&harness.output), String::from_utf8_lossy(&expected), "example {}", report.index);
        }
    }

    #[test]
    fn large_array_observations_use_bounded_code() {
        let p = program("pub fn id(x: &[u8; 65535]) -> u8 { x[0] }\n", "spec fn zeros() -> [u8; 65535] { [0u8; 65535] }\npub fn id(x: &[u8; 65535]) -> u8 ensures result == x[0];\nexample id(zeros()) == 0;\n");
        let reports = Interpreter::new(&p).unwrap().run_examples(&mut Vec::new()).unwrap();
        let mut g = Gen::new(&p);
        let mut body = Vec::new();
        let ty = Ty::Array(Box::new(Ty::Int(IntTy::U8)), 65535);
        let v = makoto_interp::to_exec(&p, &reports.examples[0].inputs[0], &ty).unwrap();
        let l = g.value(&mut body, &v, &ty, false).unwrap();
        g.observe(&mut body, Place::local(l), &ty).unwrap();
        assert!(g.locals.len() < 32);
        let mut suite = p.clone();
        let id = append_case(&mut suite, g.finish(body));
        makoto_cgen::emit_test_suite(&suite, &[id]).unwrap();
    }
}
