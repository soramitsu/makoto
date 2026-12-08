use super::*;

#[test]
fn bad_utf8_highlights_the_invalid_prefix_after_complete_multibyte_text() {
    let file = FileId(37);
    let prefix = "// λ\r\n";
    assert_eq!(decode_source(file, prefix.as_bytes()).unwrap(), prefix);
    for (bad, width) in [
        (&[0x80][..], 1),
        (&[0xe2, 0x82, b'!'][..], 2),
        (&[0xf0, 0x9f][..], 1),
        (&[0xc0, 0xaf][..], 1),
    ] {
        let bytes = [prefix.as_bytes(), bad].concat();
        let error = decode_source(file, &bytes).unwrap_err();
        let lo = prefix.len() as u32;
        assert_eq!(error.code, codes::INVALID_UTF8);
        assert_eq!(error.span, Span::new(file, lo, lo + width));
    }
}

#[test]
fn formatter_and_parser_agree_on_the_first_unsupported_token() {
    let file = FileId(19);
    // The source reader must retain byte offsets after both Unicode and CRLF.
    for (item, code) in [
        ("type Bad = (u8, bool);", "E0201"),
        ("enum Bad { Data(u8) }", "E0202"),
        ("type Bad = Result<u8,u8>;", "E0203"),
        ("fn bad<T>() {}", "E0204"),
        ("trait Bad {}", "E0205"),
        ("fn bad() { x.reserve(2); }", "E0206"),
        ("fn bad() { let f = |x| x; }", "E0207"),
        ("fn bad() { for i in xs {} }", "E0208"),
        ("fn bad() { loop {} }", "E0209"),
        ("fn bad() { break; }", "E0210"),
        ("fn bad() { continue; }", "E0211"),
        ("fn bad() { let x = &value; }", "E0212"),
        ("struct Bad { field: &u8 }", "E0214"),
        ("type Bad = Vec<u8>;", "E0215"),
        ("type Bad = f64;", "E0217"),
        ("type Bad = u128;", "E0218"),
        ("partial fn bad() {}", "E0219"),
        ("trusted fn bad() {}", "E0220"),
        ("extern fn bad();", "E0221"),
        ("type Bad = *mut u8;", "E0222"),
        ("fn bad() { panic!(); }", "E0223"),
        ("mod child {}", "E0224"),
        ("fn λ() {}", "E0225"),
        ("type Bad = char;", "E0226"),
        ("pub use other::f;", "E0229"),
    ] {
        let source = format!("// 日本語\r\n{item}\r\nfn next() {{}}\r\n");
        let (_, parsed) = parse_file(file, FileRole::Impl, &source);
        let error = parsed
            .iter()
            .next()
            .unwrap_or_else(|| panic!("accepted {item}"));
        assert_eq!(error.code, code, "{item}: {parsed:?}");
        assert_eq!(error.span.file, file);
        let token = &source[error.span.lo as usize..error.span.hi as usize];
        assert!(
            !token.is_empty() && item.contains(token),
            "{item}: {token:?}"
        );
        let formatting = format_file(file, &source).unwrap_err();
        let first = formatting.iter().next().unwrap();
        assert_eq!(
            (&first.code, first.span),
            (&error.code, error.span),
            "{item}"
        );
    }
}

#[test]
fn formatting_preserves_proof_scope_specification_and_execution_trees() {
    let cases = [
        (
            FileRole::Proof,
            include_str!("../tests/fixtures/ledger/src/ledger.proof.mkt"),
        ),
        (
            FileRole::Spec,
            include_str!("../tests/fixtures/divrem/src/divrem.spec.mkt"),
        ),
        (
            FileRole::Impl,
            include_str!("../tests/fixtures/search/src/main.mkt"),
        ),
    ];
    for (role, source) in cases {
        let parse = |text: &str| {
            let (ast, d) = parse_file(FileId(0), role, text);
            assert!(d.is_empty(), "{d:?}");
            debug::print_file(&ast, false)
        };
        let crlf = source.replace("\r\n", "\n").replace('\n', "\r\n");
        let canonical = format(&crlf).unwrap();
        assert_eq!(parse(&crlf), parse(&canonical));
        assert_eq!(format(&canonical).unwrap(), canonical);
    }
}
