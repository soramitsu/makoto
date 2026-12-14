//! Only embedded declarations can introduce an H4 host function. Check the
//! entire argument tuple, the result range and the write window against the
//! operation's ABI before constructing the private Core projection.
use super::*;
use ast::{BinaryOp, Expr, ExprKind};

pub(super) fn symbol_name(op: HostOp) -> Option<&'static str> {
    Some(match op {
        HostOp::X25519Public => "x25519_public_of",
        HostOp::X25519Shared => "x25519_shared_of",
        HostOp::MlKem768Public => "mlkem768_public_of",
        HostOp::MlKem768Decap => "mlkem768_decap_of",
        HostOp::ChachaSeal => "chacha_seal_of",
        HostOp::ChachaOpen => "chacha_open_of",
        HostOp::Argon2id => "argon2id_of",
        HostOp::BlsSign => "bls_sign_of",
        _ => return None,
    })
}

pub(super) fn symbol(f: &ast::SpecFnItem) -> Option<HostOp> {
    fn bytes(t: &ast::Type) -> bool {
        matches!(&t.kind, TypeKind::Seq(e) if matches!(e.kind, TypeKind::Int(ast::IntType::U8)))
    }
    let op = HostOp::ALL
        .iter()
        .copied()
        .find(|&op| symbol_name(op) == Some(&f.name.name))?;
    let [inputs @ .., HostParam::Buffer] = op.params() else {
        return None;
    };
    (f.body.is_none()
        && f.generics.is_none()
        && f.self_param.is_none()
        && f.clauses.is_empty()
        && bytes(&f.ret)
        && f.params.len() == inputs.len()
        && f.params.iter().zip(inputs).all(|(arg, kind)| {
            arg.ghost.is_none()
                && match kind {
                    HostParam::Bytes => bytes(&arg.ty),
                    HostParam::Word => matches!(arg.ty.kind, TypeKind::Int(ast::IntType::Usize)),
                    HostParam::U32 => matches!(arg.ty.kind, TypeKind::Int(ast::IntType::U32)),
                    _ => false,
                }
        }))
    .then_some(op)
}

fn call<'a>(e: &'a Expr, name: &str) -> Option<&'a [ast::Arg]> {
    let ExprKind::Call(call) = &e.kind else {
        return None;
    };
    (call.callee.prefix.is_none()
        && call.callee.name.name == name
        && call.generics.is_none()
        && call.args.iter().all(|arg| arg.borrow.is_none()))
    .then_some(&call.args)
}

fn named(e: &Expr, name: &str) -> bool {
    matches!(&e.kind, ExprKind::Path(p) if p.prefix.is_none() && p.name.name == name)
}

fn view(e: &Expr, name: &str) -> bool {
    matches!(&e.kind, ExprKind::View(v) if named(v, name))
}

// In these eight signatures each usize counts the immediately preceding
// bytes. Preserve the count as an input alongside the projected prefix.
fn counted(op: HostOp, i: usize) -> bool {
    matches!(op.params().get(i + 1), Some(HostParam::Word))
}

fn shape(op: HostOp, d: &ast::FnItem) -> Option<()> {
    let [inputs @ .., output] = d.params.as_slice() else {
        return None;
    };
    let [range, window, post] = d.clauses.as_slice() else {
        return None;
    };
    if d.name.name != op.name()
        || d.params.len() != op.params().len()
        || !matches!(&range.kind, ClauseKind::Ensures(_))
        || !matches!(&window.kind, ClauseKind::Writes {buf, ..} if buf.name == output.name.name)
    {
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
    if !matches!(res.kind, ExprKind::Result)
        || !matches!(&zero.kind, ExprKind::Int(n) if n.value == "0" && n.suffix.is_none())
    {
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
    let [written] = call(lhs, "written")? else {
        return None;
    };
    let args = call(rhs, symbol_name(op)?)?;
    if !named(&written.expr, &output.name.name) || args.len() != inputs.len() {
        return None;
    }
    for (i, arg) in args.iter().enumerate() {
        let name = &inputs[i].name.name;
        let valid = match op.params()[i] {
            HostParam::Bytes if counted(op, i) => {
                let [buf, len] = call(&arg.expr, "prefix")? else {
                    return None;
                };
                view(&buf.expr, name) && named(&len.expr, &inputs[i + 1].name.name)
            }
            HostParam::Bytes => view(&arg.expr, name),
            HostParam::Word | HostParam::U32 => named(&arg.expr, name),
            _ => false,
        };
        if !valid {
            return None;
        }
    }
    Some(())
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
            format!(
                "invalid {} success window or determinism clause",
                d.name.name
            ),
        );
        ds
    };
    let Some(Intrinsic::Host(op)) = record.intrinsic else {
        return Err(invalid());
    };
    shape(op, d).ok_or_else(invalid)?;
    let mut ordinary = d.clone();
    ordinary.clauses.pop();
    super::attach(env, record, &[], &ordinary)?;

    let local = |i: usize| {
        let k = record.params[i].local;
        s_local(k, record.locals[k.index()].ty.clone())
    };
    let index = record.params.len() - 1;
    let result = || s_result(Ty::Int(IntTy::I64));
    let (end, success_count) = match op {
        HostOp::ChachaSeal | HostOp::ChachaOpen => {
            let n = s_lift(local(index - 1));
            let end = if op == HostOp::ChachaSeal {
                s_add(n, s_int(16))
            } else {
                s_sub(n, s_int(16))
            };
            let success_count = s_eq(s_lift(result()), end.clone());
            (end, success_count)
        }
        _ => {
            let n = match op {
                HostOp::X25519Public
                | HostOp::X25519Shared
                | HostOp::MlKem768Decap
                | HostOp::Argon2id => 32,
                HostOp::MlKem768Public => 1184,
                HostOp::BlsSign => 96,
                _ => return Err(invalid()),
            };
            (s_int(n), s_eq(result(), s_mint(n, IntTy::I64)))
        }
    };
    let range = s_or(
        s_and(
            s_le(s_int(-4095), s_lift(result())),
            s_le(s_lift(result()), s_int(-1)),
        ),
        success_count,
    );
    let window = super::window(record, record.params[index].local, s_int(0), end.clone());
    if !matches!(record.ensures.as_slice(), [first, second] if first.prop == range && second.prop == window)
    {
        return Err(invalid());
    }

    // Core represents H4 by a call carrying the input tuple (03 §6.2).
    // Ukehi uses the host symbol for the output and reads only the call
    // arguments. The projection itself is private and has no host semantics.
    let ty = Ty::Seq(Box::new(Ty::Int(IntTy::U8)));
    let id = SpecFnId(program.spec_fns.len() as u32);
    let mut module = String::from("__makoto_intrinsics");
    while env.loaded.modules.iter().any(|m| m.name == module) {
        module.push('_');
    }
    let name = format!("{}_input", op.name().trim_start_matches("os_"));
    let mut projection = SpecFnBuilder::new(&module, &name, ty.clone());
    let mut args = Vec::with_capacity(index);
    let mut first = None;
    for i in 0..index {
        let input = match op.params()[i] {
            HostParam::Bytes if counted(op, i) => {
                s_subrange(s_view(local(i)), s_int(0), s_lift(local(i + 1)))
            }
            HostParam::Bytes => s_view(local(i)),
            HostParam::U32 | HostParam::Word => local(i),
            _ => return Err(invalid()),
        };
        let param = if op == HostOp::X25519Public {
            "key"
        } else {
            &d.params[i].name.name
        };
        first.get_or_insert(projection.param(param, input.ty.clone()));
        args.push(input);
    }
    let body = projection.var(first.ok_or_else(invalid)?);
    let mut input_fn = projection.finish(None, body);
    input_fn.span = first_use;
    program.spec_fns.push(input_fn);

    let written = s_subrange(s_view(local(index)), s_int(0), end);
    let derived = s_call(id, args, ty);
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
        let span = Span {
            file: makoto_base::FileId(0),
            lo: 3,
            hi: 7,
        };
        attach(&mut env, &mut program, &mut record, &good[op.name()], span).unwrap();
        assert_eq!(program.spec_fns[0].span, span);
        assert_eq!(record.ensures.len(), 3);
        assert_eq!(program.spec_fns.len(), 1);
        assert!(record.requires.is_empty());
    }

    #[test]
    fn h4_rejects_reordered_inputs_truncated_tuples_and_changed_widths() {
        let mut diagnostics = Diagnostics::new();
        let source = [("src/main.mkt", b"fn main() {}".as_slice())];
        let loaded =
            crate::load::load(&source, &[], LanguageProfile::V0_2, &mut diagnostics).unwrap();
        let mut env = Env::new(&loaded, LanguageProfile::V0_2);
        let mut program = build::ProgramBuilder::new("test").finish();
        for (op, from, to) in [
            (HostOp::X25519Shared, "sk@, pk@", "pk@, sk@"),
            (HostOp::MlKem768Public, "out[0 .. 1184]", "out[0 .. 32]"),
            (HostOp::MlKem768Decap, "seed@, ct@", "seed@"),
            (HostOp::BlsSign, "prefix(msg@, n)", "msg@"),
            (HostOp::BlsSign, "dst@, aug@", "aug@, dst@"),
            (HostOp::BlsSign, "result == 96", "result == 32"),
            (
                HostOp::Argon2id,
                "salt@, memory, time_cost",
                "salt@, time_cost, memory",
            ),
            (HostOp::ChachaSeal, "prefix(aad@, an)", "prefix(aad@, n)"),
            (HostOp::ChachaSeal, "n as int + 16", "n as int - 16"),
            (HostOp::ChachaOpen, "out[0 .. n - 16]", "out[0 .. n + 16]"),
            (HostOp::ChachaOpen, "prefix(data@, n)", "prefix(data@, an)"),
            (HostOp::ChachaOpen, "chacha_open_of(", "chacha_seal_of("),
        ] {
            let offset = DECLARATIONS
                .find(&format!("pub fn {}(", op.name()))
                .unwrap();
            let (before, rest) = DECLARATIONS.split_at(offset);
            let changed = format!("{before}{}", rest.replacen(from, to, 1));
            assert_ne!(changed, DECLARATIONS);
            let table = declarations(&changed).unwrap();
            let mut record = build::intrinsic_record(&program, Intrinsic::Host(op), &[]).unwrap();
            let errors = attach(
                &mut env,
                &mut program,
                &mut record,
                &table[op.name()],
                Span::DUMMY,
            )
            .unwrap_err();
            assert_eq!(errors.iter().next().unwrap().code, "U0008", "{op:?} {from}");
            assert!(program.spec_fns.is_empty());
        }
        for (from, to) in [
            ("n: usize, dst: Seq<u8>", "n: u32, dst: Seq<u8>"),
            ("n: usize, salt: Seq<u8>", "n: Seq<u8>, salt: Seq<u8>"),
            ("fn chacha_open_of", "fn chacha_seal_of"),
            ("fn os_bls_sign", "fn os_other"),
        ] {
            let changed = DECLARATIONS.replacen(from, to, 1);
            assert_ne!(changed, DECLARATIONS);
            assert!(declarations(&changed).is_err(), "{from}");
        }
    }
}
