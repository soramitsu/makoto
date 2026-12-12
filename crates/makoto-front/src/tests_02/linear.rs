use super::*;

fn with_net(src: &str) -> Result<Program, Diagnostics> {
    let files = [
        ("src/main.mkt", src.as_bytes()),
        ("src/net.mkt", include_bytes!("../../../../std/net.mkt").as_slice()),
        ("src/net.spec.mkt", include_bytes!("../../../../std/net.spec.mkt").as_slice()),
    ];
    let options = Options { package: "network".into(), ..Options::default() };
    check_linked_package_with_std(LanguageProfile::V0_2, &files, &options, &["net".into()], &BTreeSet::from(["net".into()]))
        .map(|output| output.program)
}

#[test]
fn close_before_propagating_receive_error() {
    let src = "use std::net;
        fn one(s: net::TcpStream) -> Result<u8, i64> uses net {
            let mut buf: [u8; 1] = [0u8; 1];
            let result_of_recv = s.recv(&mut buf, 300);
            s.close();
            let count: usize = result_of_recv?;
            Ok(buf[0])
        }
        fn main() {}";
    let program = with_net(src).unwrap();
    makoto_validate::validate(&program).unwrap();
    let all = stmts(&program);
    assert!(all.iter().any(|s| matches!(s, StmtKind::Let { rv: Rvalue::Unpack(Operand::Move(_)), .. })));
    for op in [HostOp::Connect, HostOp::Recv, HostOp::NetClose] {
        assert!(program.fns.iter().any(|f| f.intrinsic == Some(Intrinsic::Host(op))));
    }

    let leaked = src.replace("s.close();", "").replace("Ok(buf[0])", "s.close(); Ok(buf[0])");
    let errors = with_net(&leaked).unwrap_err();
    assert!(errors.iter().any(|d| d.code == codes::LINEAR_NOT_CONSUMED && d.span.lo as usize == leaked.find("result_of_recv?").unwrap()), "{errors:?}");
}

#[test]
fn stream_cannot_be_duplicated_or_forged() {
    for (body, code) in [
        ("s.close(); s.close();", codes::USE_AFTER_MOVE),
        ("let raw = s.handle; s.close();", codes::PRIVATE_FIELD),
        ("let net::TcpStream { handle } = s;", codes::PRIVATE_FIELD),
        ("s.close(); let other = net::TcpStream { handle: 1 }; other.close();", codes::PRIVATE_FIELD),
    ] {
        let src = format!("use std::net; fn f(s: net::TcpStream) uses net {{ {body} }} fn main() {{}}");
        let errors = with_net(&src).unwrap_err();
        assert!(errors.iter().any(|d| d.code == code), "{body}: {errors:?}");
    }
}

#[test]
fn linear_unpack_owns_the_exact_field() {
    let src = "#[linear] struct Token { code: u8 }
        fn extract(t: Token) -> u8 { let Token { code } = t; code }
        fn main() -> u8 { extract(Token { code: 37 }) }";
    let (program, json) = ok02(src);
    assert!(json.contains("\"Unpack\""));
    let run = makoto_interp::Interpreter::new(&program).unwrap().run_entry(&mut vec![]).unwrap();
    assert_eq!(run.exit_status, Some(37));
    err02(&src.replace("= t; code", "= t; let again = t; code"), codes::USE_AFTER_MOVE);
    err02(
        "#[linear] struct Pair { a: u8, b: u8 }
         fn unpack(pair: Pair) -> u8 { let Pair { a, .. } = pair; a } fn main() {}",
        codes::LINEAR_NOT_CONSUMED,
    );

    // The Core validator independently rejects a partial move, a Copy, and
    // an unpack whose destination type differs from the extracted field.
    for mutation in 0..3 {
        let mut broken = program.clone();
        if mutation == 1 {
            let op = broken.fns.iter_mut().flat_map(|f| f.body.iter_mut().flatten()).find_map(|stmt| match &mut stmt.kind {
                StmtKind::Let { rv: Rvalue::Unpack(op), .. } => Some(op),
                _ => None,
            }).unwrap();
            let Operand::Move(l) = *op else { panic!() };
            *op = Operand::Copy(l);
        } else {
            let TypeDef::Struct(token) = &mut broken.types[0] else { panic!() };
            if mutation == 0 {
                token.fields.push(FieldDef { name: "other".into(), ty: Ty::Bool });
            } else {
                token.fields[0].ty = Ty::Bool;
            }
        }
        let errors = makoto_validate::validate(&broken).unwrap_err();
        assert!(errors.iter().any(|d| d.message.to_lowercase().contains("unpack")), "{errors:?}");
    }
}

#[test]
fn nested_fallible_calls_do_not_lose_the_mutable_argument_rule() {
    let src = "fn change(x: &mut u8) -> Result<u8, u8> { x = 2; Ok(1) }
        fn f() -> Result<u8, u8> { let mut x: u8 = 0; let n = change(&mut x)?; Ok(n) }
        fn main() {}";
    ok02(src);
    err02(&src.replace("change(&mut x)?;", "change(&mut x)? + x;"), codes::MUT_CALL_POSITION);
}
