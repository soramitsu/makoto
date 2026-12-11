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
use makoto_interp::{ExamplesReport, Outcome, Run, SpecValue, TestsReport, Value};
use makoto_validate::build as b;
use serde_json::json;
use std::path::Path;

/// The marker printed before the observations.
pub const MARKER: &[u8] = b"\n#makoto-observations";

/// Run every test and example natively and compare; returns the number of disagreements.
/// Fails (with diagnostics) only when the native tool environment is unavailable.
pub(crate) fn compare_all(
    verified: &VerifiedPackage<'_>,
    tests: &TestsReport,
    examples: &ExamplesReport,
    work: &Path,
    r: &Reporter,
) -> Result<usize, Diagnostics> {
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
        r.record(kind, json!({ "name": name, "mode": "native", "passed": passed, "skipped": skipped }));
    };
    let mut suite = p.clone();
    let mut ids = Vec::new();
    let mut runs = Vec::new();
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
        ids.push(append_case(&mut suite, harness));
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
        let built = example_harness(p, ex, &e.inputs);
        let (harness, observed) = match built {
            Ok(h) => h,
            Err(why) => {
                skipped += 1;
                r.diagnostic(&Diagnostic::warning(codes::NATIVE_SKIPPED, ex.span, format!("example `{name}` not run natively: {why}")), &pkg.map);
                record("example", &name, false, true);
                continue;
            }
        };
        ids.push(append_case(&mut suite, harness));
        runs.push(("example", name, ex.span, run, observed));
    }
    if !ids.is_empty() {
        let runtime = crate::compiler::runtime_of(verified.package());
        let built = super::build_checked_with(&suite, &ids, &runtime, &recipe, work)?;
        for (index, (kind, name, span, run, observed)) in runs.iter().enumerate() {
            if let Some(why) = judge(&built.path, index, work, run, observed)? {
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
    Ok(disagreements)
}

// Append without renumbering any original function or changing a source fault identity.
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
fn judge(binary: &Path, index: usize, work: &Path, run: &Run, observed: &[usize]) -> Result<Option<String>, Diagnostics> {
    let out = std::process::Command::new(binary)
        .arg(index.to_string())
        .current_dir(work)
        .env_clear()
        .output()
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
            if status != Some(0) || !out.stderr.is_empty() {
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
            let id = String::from_utf8_lossy(&out.stderr).split_whitespace().next().unwrap_or("").to_string();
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
        Value::Big(x, _) => out.extend_from_slice(x.to_string().as_bytes()),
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
    locals: Vec<LocalDecl>,
}

fn stmt(kind: StmtKind) -> Stmt {
    Stmt { kind, site: Site(0), span: Span::DUMMY }
}

impl<'p> Gen<'p> {
    fn new(p: &'p Program) -> Self {
        Gen { p, locals: Vec::new() }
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
        out.push(stmt(StmtKind::Call { dst: None, callee: Callee::Fn(b::intrinsic_id(which)), args, ghost_args: Vec::new() }));
    }

    fn text(&mut self, out: &mut Vec<Stmt>, s: &str) {
        self.print(out, Intrinsic::PrintStr, Some(Operand::Const(ConstVal::Bytes(s.as_bytes().to_vec()))));
    }

    /// Initialize a fresh local of type `t` with `v`.
    fn value(&mut self, out: &mut Vec<Stmt>, v: &Value, t: &Ty, mutable: bool) -> Result<LocalId, String> {
        let base = t.base(self.p).clone();
        let rv = match (v, &base) {
            (Value::Unit, Ty::Unit) => Rvalue::Use(Operand::Const(ConstVal::Unit)),
            (Value::Bool(x), Ty::Bool) => Rvalue::Use(Operand::Const(ConstVal::Bool(*x))),
            (Value::Int(x, it), Ty::Int(bt)) if it == bt => Rvalue::Use(Operand::Const(ConstVal::int(*x, *it))),
            (Value::Enum(id, k), Ty::Enum(_)) => Rvalue::Variant { ty: *id, index: *k, fields: Vec::new() },
            (Value::Option(None), Ty::Option(_)) => Rvalue::None,
            (Value::Option(Some(x)), Ty::Option(e)) => {
                let l = self.value(out, x, e, false)?;
                Rvalue::Some(Operand::Copy(l))
            }
            (Value::Array(xs), Ty::Array(e, _) | Ty::Slice(e)) => {
                if let Some(first) = xs.first().filter(|first| e.is_copy(self.p) && xs.iter().all(|x| x == *first)) {
                    let l = self.value(out, first, e, false)?;
                    Rvalue::Repeat { elem: Operand::Copy(l), len: xs.len() as u32 }
                } else {
                    let mut ops = Vec::new();
                    for x in xs {
                        let l = self.value(out, x, e, false)?;
                        ops.push(Operand::Copy(l));
                    }
                    Rvalue::Array(ops)
                }
            }
            (Value::Struct(id, xs), Ty::Struct(_)) => {
                let TypeDef::Struct(s) = self.p.ty(*id) else { return Err("not a struct".into()) };
                let tys: Vec<Ty> = s.fields.iter().map(|f| f.ty.clone()).collect();
                let mut ops = Vec::new();
                for (x, ft) in xs.iter().zip(&tys) {
                    let l = self.value(out, x, ft, false)?;
                    ops.push(if ft.is_copy(self.p) { Operand::Copy(l) } else { Operand::Move(l) });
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
            out.push(stmt(StmtKind::Let { dst: r, rv: Rvalue::Coerce(Operand::Copy(l)) }));
            return Ok(r);
        }
        Ok(l)
    }

    /// Print the value at `place` (of type `t`) in the observation format.
    fn observe(&mut self, out: &mut Vec<Stmt>, place: Place, t: &Ty) -> Result<(), String> {
        let base = t.base(self.p).clone();
        match &base {
            Ty::Unit => self.text(out, "()"),
            Ty::Bool => {
                let l = self.local(Ty::Bool, false);
                out.push(stmt(StmtKind::Let { dst: l, rv: Rvalue::Load(place) }));
                self.print(out, Intrinsic::PrintBool, Some(Operand::Copy(l)));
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
            Ty::Array(e, n) => {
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
                let head = vec![b::let_(more, bin(BinOp::Lt, k(i128::from(*n))))];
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
                let remaining = b::s_sub(b::s_int(i128::from(*n)), b::s_lift(b::s_local(i, ty)));
                out.push(b::while_(head, Operand::Copy(more), vec![], vec![remaining], body));
                self.text(out, "]");
            }
            Ty::Struct(id) => {
                let TypeDef::Struct(s) = self.p.ty(*id) else { return Err("not a struct".into()) };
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

    fn finish(self, mut body: Vec<Stmt>) -> Func {
        body.push(stmt(StmtKind::Return { value: None }));
        b::number_sites(&mut body);
        Func {
            name: QName::new("main", "harness"),
            public: false,
            test: false,
            inline_always: false,
            params: Vec::new(),
            ret: Ty::Unit,
            locals: self.locals,
            requires: Vec::new(),
            ensures: Vec::new(),
            decreases: Vec::new(),
            effects: vec![Effect::Io],
            body: Some(body),
            intrinsic: None,
            partial: false,
            span: Span::DUMMY,
        }
    }

    /// `result = f(args); print observations`.
    fn call_and_observe(&mut self, out: &mut Vec<Stmt>, f: FnId, args: Vec<Arg>, ghost: Vec<Spec>, refs: &[(LocalId, Ty)]) -> Result<(), String> {
        let ret = self.p.func(f).ret.clone();
        let dst = (ret != Ty::Unit).then(|| self.local(ret.clone(), false));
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

/// The harness of an `example`, and the parameter indices of its observed `&mut` referents.
fn example_harness(p: &Program, ex: &Example, inputs: &[SpecValue]) -> Result<(Func, Vec<usize>), String> {
    let f = p.func(ex.callee);
    if Some(ex.callee) == p.entry {
        return Err("the callee is the entry point".into());
    }
    let mut g = Gen::new(p);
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
        let l = g.value(&mut body, &v, &ty, prm.mode == ParamMode::RefMut)?;
        let storage = g.locals[l.index()].ty.clone();
        match prm.mode {
            ParamMode::Value => args.push(Arg::Value(if ty.is_copy(p) { Operand::Copy(l) } else { Operand::Move(l) })),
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
    Ok((g.finish(body), observed))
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
    fn example_harnesses_are_well_formed_and_observe_mut_referents() {
        let p = program(
            "pub fn put(a: &mut [u32], x: u32) -> Option<u32> {\n    if a.len() == 0 {\n        return None;\n    }\n    a[0] = x;\n    Some(x)\n}\n",
            "pub fn put(a: &mut [u32], x: u32) -> Option<u32>\n    ensures true;\n\nexample put([1, 2] => [7, 2], 7) == Some(7);\nexample put([] => [], 7) != Some(7);\n",
        );
        for report in Interpreter::new(&p).unwrap().run_examples(&mut Vec::new()).unwrap().examples {
            let (h, observed) = example_harness(&p, &p.examples[report.index], &report.inputs).expect("a harness");
            assert_eq!(observed, vec![0]);
            let mut suite = p.clone();
            let id = append_case(&mut suite, h);
            makoto_cgen::emit_test_suite(&suite, &[id]).unwrap();
            assert!(makoto_cgen::emit_test_suite(&suite, &[]).is_err());
            assert!(makoto_cgen::emit_test_suite(&suite, &[FnId(u32::MAX)]).is_err());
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
