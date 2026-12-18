//! [0.2] Source of the trusted intrinsic records. Only the compiled-in
//! declarations can add clauses. User modules cannot replace them.
use crate::body::{ItemCx, Kind};
use crate::codes;
use crate::env::Env;
use crate::spec::SMode;
use makoto_base::{Diagnostic, Diagnostics, Span};
use makoto_core::*;
use makoto_syntax::ast::{self, ClauseKind, FileRole, GenericArg, GenericParamKind, TypeKind};
use makoto_validate::build;
use std::collections::BTreeMap;
use std::sync::OnceLock;

mod crypto;

pub(crate) const DECLARATIONS: &str = include_str!("../../../std/intrinsics.spec.mkt");

fn declarations(text: &str) -> Result<BTreeMap<String, ast::FnItem>, String> {
    let (tree, d) = makoto_syntax::parse_file(Span::DUMMY.file, FileRole::Spec, text);
    if d.has_errors() {
        return Err(format!("invalid embedded intrinsic declarations: {d:?}"));
    }
    let mut names = BTreeMap::new();
    let mut symbols = std::collections::BTreeSet::new();
    for item in tree.items {
        if let ast::ItemKind::SpecFn(f) = &item.kind {
            if !item.vis.is_pub()
                || !item.attrs.is_empty()
                || !crypto::symbol(f).is_some_and(|op| symbols.insert(op))
            {
                return Err("unexpected intrinsic spec function declaration".into());
            }
            continue;
        }
        let ast::ItemKind::Fn(f) = item.kind else {
            return Err("expected an intrinsic function declaration".into());
        };
        if f.body.is_some()
            || f.partial.is_some()
            || f.self_param.is_some()
            || !item.attrs.is_empty()
            || !item.vis.is_pub()
        {
            return Err(format!("invalid intrinsic declaration: {}", f.name.name));
        }
        if names.insert(f.name.name.clone(), f).is_some() {
            return Err("duplicate embedded intrinsic declaration".into());
        }
    }
    for &op in HostOp::ALL {
        if crypto::symbol_name(op).is_some()
            && symbols.contains(&op) != names.contains_key(op.name())
        {
            return Err(format!(
                "{} and its symbol must be declared together",
                op.name()
            ));
        }
    }
    Ok(names)
}

/// The declaration's closed type language. Resolve no names from the user's package.
fn value_type(t: &ast::Type, param: Option<(&str, &Ty)>) -> Option<Ty> {
    match &t.kind {
        TypeKind::Bool => Some(Ty::Bool),
        TypeKind::Int(i) => Some(Ty::Int(crate::types::int_ty(*i))),
        TypeKind::Unit => Some(Ty::Unit),
        TypeKind::Path(p) if p.prefix.is_none() => param
            .filter(|(n, _)| p.name.name == *n)
            .map(|(_, t)| t.clone()),
        TypeKind::Option(e) => Some(Ty::Option(Box::new(value_type(e, param)?))),
        TypeKind::Instance { path, args } if path.prefix.is_none() => {
            let [GenericArg::Type(e)] = args.args.as_slice() else {
                return None;
            };
            crate::heap::owner_type(&path.name.name, value_type(e, param)?)
        }
        _ => None,
    }
}

fn signature(d: &ast::FnItem, types: &[Ty], record: &Func) -> bool {
    let param = match (&d.generics, types) {
        (None, []) => None,
        (Some(g), [t]) if g.params.len() == 1 => match &g.params[0].kind {
            GenericParamKind::Type { name, bounds } => {
                let needs_copy =
                    matches!(record.intrinsic, Some(Intrinsic::Heap(op)) if op.requires_copy());
                let copy_bound = matches!(bounds.as_slice(), [ast::Bound { kind: ast::BoundKind::Trait(tr), .. }]
                    if tr.path.prefix.is_none() && tr.path.name.name == "Copy" && tr.args.is_none());
                if (needs_copy && !copy_bound) || (!needs_copy && !bounds.is_empty()) {
                    return false;
                }
                Some((name.name.as_str(), t))
            }
            _ => return false,
        },
        _ => return false,
    };
    let ret = d
        .ret
        .as_ref()
        .map_or(Some(Ty::Unit), |t| value_type(t, param));
    if ret.as_ref() != Some(&record.ret) || d.params.len() != record.params.len() {
        return false;
    }
    for (p, formal) in d.params.iter().zip(&record.params) {
        let loan = |w: bool| if w { ParamMode::RefMut } else { ParamMode::Ref };
        let (mode, ty) = match &p.ty.kind {
            TypeKind::Ref { mutable, referent } => (loan(*mutable), value_type(referent, param)),
            TypeKind::SliceRef { mutable, elem } => (
                loan(*mutable),
                value_type(elem, param).map(|e| Ty::Slice(Box::new(e))),
            ),
            _ => (ParamMode::Value, value_type(&p.ty, param)),
        };
        if p.ghost.is_some()
            || mode != formal.mode
            || ty.as_ref() != Some(&record.locals[formal.local.index()].ty)
        {
            return false;
        }
    }
    let mut effects = Vec::new();
    for c in &d.clauses {
        if let ClauseKind::Uses(es) = &c.kind {
            for e in es {
                let Some(effect) = Effect::from_name(&e.name) else {
                    return false;
                };
                effects.push(effect);
            }
        }
    }
    effects.sort();
    effects == record.effects
}

/// The supported clauses use a closed fragment. In particular no package
/// function may occur. Erase embedded positions before hashing or replay.
fn normalize(e: &mut Spec) -> bool {
    use SpecKind::*;
    e.span = Span::DUMMY;
    match &mut e.kind {
        Local(_) | Bound(_) | Result | Unit | Int(_) | Bool(_) | SeqEmpty => true,
        Match(scrutinee, arms) => {
            matches!(scrutinee.ty, Ty::Option(_))
                && normalize(scrutinee)
                && arms.iter_mut().all(|a| {
                    matches!(
                        &a.pattern,
                        SpecPattern::Some(Option::Some(Binder {
                            range: Option::None,
                            ..
                        })) | SpecPattern::None
                    ) && normalize(&mut a.body)
                })
        }
        Old(x) | View(x) | Lift(x) | Not(x) | Neg(x) | Capacity(x) | SeqLen(x) => normalize(x),
        Binary(_, x, y) | SeqPush(x, y) | SeqConcat(x, y) | SeqIndex(x, y) => {
            normalize(x) && normalize(y)
        }
        SeqUpdate(s, i, v) | SeqSubrange(s, i, v) => normalize(s) && normalize(i) && normalize(v),
        _ => false,
    }
}

/// H3 (ch. 03 §6.2) expands a trusted writes window. A valid window
/// preserves only length and the bytes outside it, even on a short read.
/// An invalid window preserves the entire buffer and reports failure.
fn window(record: &Func, buf: LocalId, a: Spec, b: Spec) -> Spec {
    use build::*;
    let local = || s_local(buf, record.locals[buf.index()].ty.clone());
    let out = || s_view(local());
    let old_out = || s_view(s_old(local()));
    let valid = s_and(
        s_and(s_le(s_int(0), a.clone()), s_le(a.clone(), b.clone())),
        s_le(b.clone(), s_len(old_out())),
    );
    let length = s_eq(s_len(out()), s_len(old_out()));
    let prefix = s_eq(
        s_subrange(out(), s_int(0), a.clone()),
        s_subrange(old_out(), s_int(0), a),
    );
    let suffix = s_eq(
        s_subrange(out(), b.clone(), s_len(out())),
        s_subrange(old_out(), b, s_len(old_out())),
    );
    let failed = s_lt(s_lift(s_result(record.ret.clone())), s_int(0));
    s_if(
        valid,
        s_and(s_and(length, prefix), suffix),
        s_and(s_eq(out(), old_out()), failed),
    )
}

/// The contracts are compiled into the toolchain. Never report positions in
/// this synthetic input as if they came from the user's package. In particular
/// a malformed host clause may fail before a Core record exists for Ukehi to
/// inspect. It is still a contract-shape refusal (04 §9.12).
fn attach(
    env: &mut Env,
    record: &mut Func,
    types: &[Ty],
    d: &ast::FnItem,
) -> Result<(), Diagnostics> {
    let saved = std::mem::take(&mut env.diags);
    let result = lower_contract(env, record, types, d);
    let emitted = std::mem::replace(&mut env.diags, saved);
    let reason = match result {
        Ok(()) if !emitted.has_errors() => return Ok(()),
        Ok(()) => format!("invalid intrinsic declaration in {}", record.name),
        Err(reason) => reason,
    };
    if let Some(Intrinsic::Host(op)) = record.intrinsic {
        let mut errors = Diagnostics::new();
        errors.error(
            "U0008",
            Span::DUMMY,
            format!("host record `{}`: {reason}", op.name()),
        );
        return Err(errors);
    }
    Err(invalid(reason))
}

fn lower_contract(
    env: &mut Env,
    record: &mut Func,
    types: &[Ty],
    d: &ast::FnItem,
) -> Result<(), String> {
    if !signature(d, types, record) {
        return Err(format!(
            "intrinsic contract signature differs from schema: {}",
            record.name
        ));
    }
    let mut context = env.fns[0].head().0.ctx();
    context.role = FileRole::Spec;
    context.instance = None;
    let kind = Kind::Fn {
        ret: record.ret.clone(),
        effects: record.effects.clone(),
        partial: false,
    };
    let mut cx = ItemCx::new(env, context, kind);
    for (p, formal) in d.params.iter().zip(&record.params) {
        if cx.lookup(&p.name.name).is_some() {
            return Err(format!("duplicate intrinsic parameter: {}", p.name.name));
        }
        cx.add_param(
            &p.name.name,
            record.locals[formal.local.index()].ty.clone(),
            formal.mode,
            Span::DUMMY,
        );
    }
    for c in &d.clauses {
        let (expr, mode, dst) = match &c.kind {
            ClauseKind::Uses(_) => continue,
            ClauseKind::Writes { buf, lo, hi } => {
                let invalid = || format!("invalid writes window in {}", record.name);
                let i = d
                    .params
                    .iter()
                    .position(|p| p.name.name == buf.name)
                    .ok_or_else(invalid)?;
                let p = &record.params[i];
                if !matches!(record.intrinsic, Some(Intrinsic::Host(_)))
                    || p.mode != ParamMode::RefMut
                    || record.locals[p.local.index()].ty != Ty::Slice(Box::new(Ty::Int(IntTy::U8)))
                {
                    return Err(invalid());
                }
                let mode = SMode {
                    calls_ok: false,
                    ..SMode::params()
                };
                let mut a = cx.spec_int(&lo.expr, mode).map_err(|_| invalid())?;
                let mut b = cx.spec_int(&hi.expr, mode).map_err(|_| invalid())?;
                if !normalize(&mut a) || !normalize(&mut b) {
                    return Err(invalid());
                }
                let prop = window(record, p.local, a, b);
                record.ensures.push(Clause {
                    prop,
                    origin: ClauseOrigin::Intrinsic,
                    span: Span::DUMMY,
                });
                continue;
            }
            ClauseKind::Requires(_) if matches!(record.intrinsic, Some(Intrinsic::Host(_))) => {
                return Err("a host operation may not have a requires clause (H1)".into());
            }
            ClauseKind::Requires(e) => (e, SMode::params(), &mut record.requires),
            ClauseKind::Ensures(e) => (
                e,
                SMode {
                    old_ok: true,
                    result: true,
                    heap_post: match record.intrinsic {
                        Some(Intrinsic::Heap(op)) => Some(op),
                        _ => None,
                    },
                    ..SMode::params()
                },
                &mut record.ensures,
            ),
            _ => return Err(format!("unsupported intrinsic clause in {}", record.name)),
        };
        let mut prop = cx
            .spec_bool(
                &expr.expr,
                SMode {
                    calls_ok: false,
                    ..mode
                },
            )
            .map_err(|_| format!("invalid intrinsic clause in {}", record.name))?;
        if !normalize(&mut prop) {
            return Err(format!(
                "unsupported intrinsic expression in {}",
                record.name
            ));
        }
        dst.push(Clause {
            prop,
            origin: ClauseOrigin::Intrinsic,
            span: Span::DUMMY,
        });
    }
    if record.ensures.is_empty() {
        return Err(format!("no contract in {}", record.name));
    }
    Ok(())
}

fn invalid(reason: String) -> Diagnostics {
    let mut d = Diagnostics::new();
    d.push(Diagnostic::error(codes::INTERNAL, Span::DUMMY, reason));
    d
}

/// Allocate the 0.2 records after the user functions, ordered by canonical
/// instance name. Calls initially use discovery order, so rewrite their targets.
pub(crate) fn append(env: &mut Env, program: &mut Program) -> Result<(), Diagnostics> {
    if !env.v02() {
        program.fns.extend(
            env.optional_intrinsics
                .iter()
                .map(|(i, _, _)| build::intrinsic_func(*i)),
        );
        return Ok(());
    }
    if env.optional_intrinsics.is_empty() {
        return Ok(());
    }
    static TABLE: OnceLock<Result<BTreeMap<String, ast::FnItem>, String>> = OnceLock::new();
    let table = TABLE
        .get_or_init(|| declarations(DECLARATIONS))
        .as_ref()
        .map_err(|e| invalid(e.clone()))?;
    let mut entries = Vec::new();
    for (k, (i, args, span)) in std::mem::take(&mut env.optional_intrinsics)
        .into_iter()
        .enumerate()
    {
        let mut f = build::intrinsic_record(program, i, &args)
            .ok_or_else(|| invalid(format!("invalid instance of {i:?}")))?;
        if let Some(d) = table.get(build::intrinsic_name(i)) {
            if matches!(i, Intrinsic::Host(op) if crypto::symbol_name(op).is_some()) {
                crypto::attach(env, program, &mut f, d, span)?;
            } else {
                attach(env, &mut f, &args, d)?;
            }
        }
        entries.push((k, f));
    }
    entries.sort_by(|(_, a), (_, b)| a.name.name.cmp(&b.name.name));
    let first = program.fns.len();
    let mut remap = vec![FnId(0); entries.len()];
    for (k, f) in entries {
        remap[k] = FnId(program.fns.len() as u32);
        program.fns.push(f);
    }
    for f in &mut program.fns[..first] {
        if let Some(b) = &mut f.body {
            crate::mono::rewrite_calls(b, &|id| {
                if id.index() < first {
                    id
                } else {
                    remap[id.index() - first]
                }
            });
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::LanguageProfile;

    #[test]
    fn slice_swap_checks_both_indices_and_uses_both_entry_values() {
        let swap = |i: usize, j: usize| {
            let source = format!(
                "fn main() -> u8 {{
                    let mut a: [u8; 3] = [1, 2, 3];
                    slice_swap(&mut a, {i}, {j});
                    a[0] * 100 + a[1] * 10 + a[2]
                }}"
            );
            let p = crate::check_linked_package_as(
                LanguageProfile::V0_2,
                &[("src/main.mkt", source.as_bytes())],
                &crate::Options::default(),
                &[],
            )
            .unwrap()
            .program;
            let f = p
                .fns
                .iter()
                .find(|f| f.intrinsic == Some(Intrinsic::Heap(HeapOp::SliceSwap)))
                .unwrap();
            assert_eq!((f.requires.len(), f.ensures.len()), (2, 2));
            assert!(f
                .requires
                .iter()
                .chain(&f.ensures)
                .all(|c| c.origin == ClauseOrigin::Intrinsic));
            let SpecKind::Binary(SpecBinOp::Eq, _, rhs) = &f.ensures[1].prop.kind else {
                panic!()
            };
            let SpecKind::SeqUpdate(first, _, second) = &rhs.kind else {
                panic!()
            };
            let SpecKind::SeqUpdate(_, _, first) = &first.kind else {
                panic!()
            };
            for v in [first, second] {
                let SpecKind::SeqIndex(seq, _) = &v.kind else {
                    panic!()
                };
                let SpecKind::View(entry) = &seq.kind else {
                    panic!()
                };
                assert!(matches!(entry.kind, SpecKind::Old(_)));
            }
            makoto_interp::Interpreter::new(&p)
                .unwrap()
                .run_entry(&mut Vec::new())
                .unwrap()
        };
        for (i, j, expected) in [(0, 1, 213), (1, 2, 132), (2, 2, 123)] {
            let entry = swap(i, j);
            assert_eq!(entry.exit_status, Some(expected));
            assert!(entry.run.contracts_ok() && entry.run.unknown.is_empty());
        }
        for (i, j) in [(3, 0), (0, 3)] {
            let entry = swap(i, j);
            assert!(matches!(
                entry.run.outcome,
                makoto_interp::Outcome::Inconclusive(_)
            ));
        }
    }

    /// S2-31 starts at the actual declaration text. Only the test prepares
    /// altered inputs. A running compiler always reads DECLARATIONS.
    #[test]
    fn s2_31_reject_changed_host_declarations() {
        let mut diagnostics = Diagnostics::new();
        let source = [("src/main.mkt", b"fn main() {}".as_slice())];
        let loaded =
            crate::load::load(&source, &[], LanguageProfile::V0_2, &mut diagnostics).unwrap();
        assert!(!diagnostics.has_errors());
        let mut env = Env::new(&loaded, LanguageProfile::V0_2);
        let program = build::ProgramBuilder::new("test").finish();
        let original = declarations(DECLARATIONS).unwrap();
        for (op, postconditions, clause) in [
            (HostOp::ReadAt, 2, "requires pos > 0"),
            (HostOp::TlsAlpn, 2, "requires h > 0"),
            (HostOp::TlsServer, 1, "requires h > 0"),
            (HostOp::Recv, 2, "requires n > 0"),
            (
                HostOp::Random,
                2,
                "ensures result >= 0 ==> written(out) == written(out)",
            ),
        ] {
            let mut record = build::intrinsic_record(&program, Intrinsic::Host(op), &[]).unwrap();
            let mut control = record.clone();
            attach(&mut env, &mut control, &[], &original[op.name()]).unwrap();
            assert_eq!(control.ensures.len(), postconditions, "{op:?}");
            assert!(control.requires.is_empty());

            let start = DECLARATIONS
                .find(&format!("pub fn {}(", op.name()))
                .unwrap();
            let mut changed = DECLARATIONS.to_owned();
            changed.insert_str(
                start + DECLARATIONS[start..].find('\n').unwrap(),
                &format!("\n    {clause}"),
            );
            let table = declarations(&changed).expect("the edit remains syntactically valid");
            let errors = attach(&mut env, &mut record, &[], &table[op.name()]).unwrap_err();
            assert_eq!(errors.len(), 1, "{errors:?}");
            let error = errors.iter().next().unwrap();
            assert_eq!(error.code, "U0008");
            assert!(error.message.contains(op.name()), "{error:?}");
            assert!(env.diags.is_empty());
        }
    }
}
