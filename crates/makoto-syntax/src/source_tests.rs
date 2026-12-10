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
    // The constructs the 0.2 profile still excludes (ch. 01 §8, ch. 09 §1).
    for (item, code) in [
        ("fn bad() -> impl Show {}", "E0205"),
        ("fn bad() { let x = &value; }", "E0212"),
        ("struct Bad { field: &u8 }", "E0214"),
        ("fn bad() { let s = \"text\"; }", "E0216"),
        ("type Bad = f64;", "E0217"),
        ("type Bad = isize;", "E0218"),
        ("trusted fn bad() {}", "E0220"),
        ("extern fn bad();", "E0221"),
        ("type Bad = *mut u8;", "E0222"),
        ("fn bad() { panic!(); }", "E0223"),
        ("#[derive(Debug)] struct Bad {}", "E0223"),
        ("mod child {}", "E0224"),
        ("fn λ() {}", "E0225"),
        ("type Bad = char;", "E0226"),
        ("fn bad<'a>() {}", "E0227"),
        ("fn bad() uses ffi {}", "E0228"),
        ("pub use other::f;", "E0229"),
        ("fn bad(x: &dyn Show) {}", "E0230"),
        ("async fn bad() {}", "E0231"),
        ("trait Bad { type Item; }", "E0232"),
        ("impl Drop for Bad {}", "E0233"),
        ("fn bad() { 'a: { } }", "E0234"),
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
