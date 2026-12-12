//! H4 contracts exist only in the embedded declarations. Never resolve a
//! determinism symbol, its argument or its window against the caller's scope.
use super::*;
use ast::{BinaryOp, Expr, ExprKind};

const NAME: &str = "x25519_public_of";

pub(super) fn symbol(f: &ast::SpecFnItem) -> bool {
    fn bytes(t: &ast::Type) -> bool {
        matches!(&t.kind, TypeKind::Seq(e) if matches!(e.kind, TypeKind::Int(ast::IntType::U8)))
    }
    f.name.name == NAME
        && f.body.is_none()
        && f.generics.is_none()
        && f.self_param.is_none()
        && f.clauses.is_empty()
        && bytes(&f.ret)
        && matches!(f.params.as_slice(), [arg] if arg.ghost.is_none() && bytes(&arg.ty))
}

fn unary<'a>(e: &'a Expr, name: &str) -> Option<&'a Expr> {
    let ExprKind::Call(call) = &e.kind else {
        return None;
    };
    let [arg] = call.args.as_slice() else {
        return None;
    };
    (call.callee.prefix.is_none()
        && call.callee.name.name == name
        && call.generics.is_none()
        && arg.borrow.is_none())
    .then_some(&arg.expr)
}

fn named(e: &Expr, name: &str) -> bool {
    matches!(&e.kind, ExprKind::Path(p) if p.prefix.is_none() && p.name.name == name)
}

fn numeral(e: &Expr, n: &str) -> bool {
    matches!(&e.kind, ExprKind::Int(l) if l.value == n && l.suffix.is_none())
}

// The actual provider either fails or writes [0, 32), determined by the
// complete input slice. In particular a lossy projection of the key, an
// unguarded equality, or the caller's old buffer must never bind the output.
fn shape(d: &ast::FnItem) -> Option<()> {
    let [sk, out] = d.params.as_slice() else {
        return None;
    };
    let [range, window, post] = d.clauses.as_slice() else {
        return None;
    };
    let ClauseKind::Ensures(_) = &range.kind else {
        return None;
    };
    let ClauseKind::Writes { buf, lo, hi } = &window.kind else {
        return None;
    };
    if buf.name != out.name.name || !numeral(&lo.expr, "0") || !numeral(&hi.expr, "32") {
        return None;
    }
    let ClauseKind::Ensures(e) = &post.kind else {
        return None;
    };
    let ExprKind::Binary {
        op: BinaryOp::Implies,
        lhs,
        rhs,
        ..
    } = &e.expr.kind
    else {
        return None;
    };
    let ExprKind::Binary {
        op: BinaryOp::Ge,
        lhs: res,
        rhs: zero,
        ..
    } = &lhs.kind
    else {
        return None;
    };
    if !matches!(res.kind, ExprKind::Result) || !numeral(zero, "0") {
        return None;
    }
    let ExprKind::Binary {
        op: BinaryOp::Eq,
        lhs,
        rhs,
        ..
    } = &rhs.kind
    else {
        return None;
    };
    let ExprKind::View(arg) = &unary(rhs, NAME)?.kind else {
        return None;
    };
    (named(unary(lhs, "written")?, &out.name.name) && named(arg, &sk.name.name)).then_some(())
}

pub(super) fn attach(
    env: &mut Env,
    program: &mut Program,
    record: &mut Func,
    d: &ast::FnItem,
    first_use: Span,
) -> Result<(), Diagnostics> {
    use build::*;
    let invalid = || {
        let mut ds = Diagnostics::new();
        ds.error(
            "U0008",
            Span::DUMMY,
            "invalid os_x25519_public success window or determinism clause",
        );
        ds
    };
    shape(d).ok_or_else(invalid)?;
    let mut ordinary = d.clone();
    ordinary.clauses.pop();
    super::attach(env, record, &[], &ordinary)?;
    // The success count is a provider guarantee. In particular, a declaration
    // promising success unconditionally would turn H4 into a false premise.
    let result = || s_result(Ty::Int(IntTy::I64));
    let range = s_or(
        s_and(
            s_le(s_int(-4095), s_lift(result())),
            s_le(s_lift(result()), s_int(-1)),
        ),
        s_eq(result(), s_mint(32, IntTy::I64)),
    );
    if !matches!(record.ensures.as_slice(), [first, _] if first.prop == range) {
        return Err(invalid());
    }

    // Core represents H4 by a call carrying the input tuple (03 §6.2).
    // This private projection is appended after source name resolution.
    // Ukehi extracts only its arguments, and always uses the separate
    // uninterpreted Host symbol for the output, never this projection body.
    let ty = Ty::Seq(Box::new(Ty::Int(IntTy::U8)));
    let id = SpecFnId(program.spec_fns.len() as u32);
    let mut module = String::from("__makoto_intrinsics");
    while env.loaded.modules.iter().any(|m| m.name == module) {
        module.push('_');
    }
    let mut projection = SpecFnBuilder::new(&module, "x25519_public_input", ty.clone());
    let key = projection.param("key", ty.clone());
    let body = projection.var(key);
    let mut input_fn = projection.finish(None, body);
    // The helper has its own result-domain obligation. Attribute that
    // obligation to the call that caused this declaration to be generated.
    input_fn.span = first_use;
    program.spec_fns.push(input_fn);

    let input = |n: usize| {
        let k = record.params[n].local;
        s_view(s_local(k, record.locals[k.index()].ty.clone()))
    };
    let written = s_subrange(input(1), s_int(0), s_int(32));
    let derived = s_call(id, vec![input(0)], ty);
    let success = s_ge(s_lift(s_result(record.ret.clone())), s_int(0));
    record.ensures.push(Clause {
        prop: s_implies(success, s_eq(written, derived)),
        origin: ClauseOrigin::Intrinsic,
        span: Span::DUMMY,
    });
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::LanguageProfile;

    #[test]
    fn h4_needs_one_bodyless_byte_sequence_symbol() {
        let declaration = "pub spec fn x25519_public_of(sk: Seq<u8>) -> Seq<u8>;";
        for changed in [
            String::new(),
            declaration.repeat(2),
            declaration.replace("pub ", ""),
            declaration.replace("Seq<u8>", "Seq<u16>"),
            declaration.replace(';', " { sk }"),
            declaration.replace("x25519_public_of", "user_public_of"),
        ] {
            let input = DECLARATIONS.replace(declaration, &changed);
            assert!(declarations(&input).is_err(), "{changed}");
        }
    }

    #[test]
    fn h4_rejects_changed_guards_windows_inputs_and_statuses() {
        let mut diagnostics = Diagnostics::new();
        let source = [("src/main.mkt", b"fn main() {}".as_slice())];
        let loaded =
            crate::load::load(&source, &[], LanguageProfile::V0_2, &mut diagnostics).unwrap();
        assert!(!diagnostics.has_errors());
        let mut env = Env::new(&loaded, LanguageProfile::V0_2);
        let mut program = build::ProgramBuilder::new("test").finish();
        let op = HostOp::X25519Public;
        let original = build::intrinsic_record(&program, Intrinsic::Host(op), &[]).unwrap();
        let declaration = DECLARATIONS
            .split_once("pub fn os_x25519_public(")
            .unwrap()
            .1;
        for (from, to) in [
            ("result == 32", "result == 0"),
            ("-4095 <= result", "-1 <= result"),
            ("out[0 .. 32]", "out[1 .. 32]"),
            ("out[0 .. 32]", "out[0 .. 31]"),
            ("result >= 0 ==> ", ""),
            ("result >= 0", "result <= 0"),
            ("written(out)", "written(sk)"),
            ("x25519_public_of(sk@)", "x25519_public_of(out@)"),
            ("x25519_public_of(sk@)", "user_public_of(sk@)"),
        ] {
            let input = DECLARATIONS.replace(declaration, &declaration.replacen(from, to, 1));
            let table = declarations(&input).expect("syntactically valid contract edit");
            let errors = attach(
                &mut env,
                &mut program,
                &mut original.clone(),
                &table[op.name()],
                Span::DUMMY,
            )
            .unwrap_err();
            assert_eq!(errors.len(), 1, "{from} → {to}");
            assert_eq!(errors.iter().next().unwrap().code, "U0008");
            assert!(program.spec_fns.is_empty());
            assert!(env.diags.is_empty());
        }
        let good = declarations(DECLARATIONS).unwrap();
        let mut record = original;
        let span = Span { file: makoto_base::FileId(0), lo: 3, hi: 7 };
        attach(&mut env, &mut program, &mut record, &good[op.name()], span).unwrap();
        assert_eq!(program.spec_fns[0].span, span);
        assert_eq!(record.ensures.len(), 3);
        assert_eq!(program.spec_fns.len(), 1);
        assert!(record.requires.is_empty());
    }
}
