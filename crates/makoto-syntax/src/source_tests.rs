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

// Reformatting can move a refusal, but must preserve which expression it
// points at, including when two unsupported constructs are nested.
fn check_profile(role: FileRole, source: &str, expected: &[&str]) {
    let inspect = |text: &str| {
        let file = FileId(12);
        let (tree, errors) = parse_file(file, role, text);
        assert!(errors.is_empty(), "{text}\n{errors:?}");
        let refusals = profile::constructs_beyond_0_1(&tree);
        let codes: Vec<_> = refusals.iter().map(|d| d.code.as_str()).collect();
        assert_eq!(codes, expected, "{text}\n{refusals:?}");
        let locations: Vec<_> = refusals
            .into_iter()
            .map(|d| {
                assert_eq!(d.span.file, file);
                let marked = &text[d.span.lo as usize..d.span.hi as usize];
                assert!(!marked.trim().is_empty());
                (d.message, marked.split_whitespace().collect::<String>())
            })
            .collect();
        (debug::file_sexp(&tree, false), locations)
    };
    let before = inspect(source);
    let formatted = format(source).unwrap();
    assert_eq!(inspect(&formatted), before);
    assert_eq!(format(&formatted).unwrap(), formatted);
}

#[test]
fn profile_gate_reports_whole_traits_but_descends_into_data_declarations() {
    check_profile(
        FileRole::Impl,
        r#"
        trait Queue<T>:Eq+Clone {
            fn head(&self)->Option<T>;
            partial fn wait(&mut self){}
            spec fn view(self)->Seq<T>;
            lemma stable(self) ensures self.view()==self.view();
        }
        impl<T:Clone> Queue<T> for Batch<T> {
            fn head(&self)->Option<T>{self.items.first()}
            spec fn view(self)->Seq<T>{self.items@}
            lemma stable(self){}
        }
    "#,
        &["E0205", "E0206"],
    );
    check_profile(
        FileRole::Impl,
        r#"
        #[derive(Copy)] enum Event<T>{Closed,Data(T),Gap{start:u128,end:u128}}
        #[derive(Clone,Eq)] struct Id(u128);
        #[linear] struct Batch<T>{items:Vec<T>} invariant |b| b.items@.len()>0
    "#,
        &[
            "E0117", "E0204", "E0202", "E0202", "E0218", "E0218", "E0117", "E0201", "E0218",
            "E0117", "E0204", "E0215", "E0100", "E0100",
        ],
    );
}

#[test]
fn profile_gate_distinguishes_ordinary_io_from_host_effects_and_views() {
    check_profile(
        FileRole::Impl,
        include_str!("../tests/fixtures/search/src/main.mkt"),
        &[],
    );
    check_profile(
        FileRole::Spec,
        r#"
        spec fn ready(h:i64)->bool;
        pub fn read(h:i64,out:&mut[u8],n:usize)->i64
            uses io,fs,net writes out[0 .. n]
            ensures written(out)==out@.subrange(0,n);
    "#,
        &["E0100", "E0228", "E0228", "E0100", "E0100"],
    );
    check_profile(
        FileRole::Impl,
        r#"
        const PREFIX:str="log";
        fn spawn(){print_str("start");std::task::spawn(move || {log("ready");});}
    "#,
        &["E0216", "E0216", "E0224", "E0207", "E0216"],
    );
}

#[test]
fn profile_gate_keeps_closure_contracts_and_type_arguments_in_order() {
    check_profile(
        FileRole::Impl,
        r#"
        type Retry<E>=partial fn(n:u8,b:&[u8])->Result<u8,E> requires n>0;
        partial fn apply<F:FnMut(&u8)->u8,const N:usize>(f:F,b:Buf<u8,8>){
            let bump=move |x:u8,y:&u8|->u8 requires x<9 {x+*y};
            let parse=|s| s.parse::<u8>()?;
            run::<u8>(bump,parse);
        }
    "#,
        &[
            "E0204", "E0219", "E0207", "E0203", "E0219", "E0204", "E0204", "E0207", "E0100",
            "E0207", "E0206", "E0100", "E0204",
        ],
    );
}

#[test]
fn profile_gate_tracks_loop_labels_borrows_and_control_flow() {
    check_profile(
        FileRole::Impl,
        r#"
        fn scan(v:&mut[u8]){
            'scan: loop {
                for cell in &mut v[1 .. 5]{*cell=0;}
                for (i,x) in v.enumerate(){if x==0{continue 'scan;}}
                while let Some(x)=next(){if x==0{break 'scan;}}
                for _ in 0..=3{tick();}
            }
        }
    "#,
        &[
            "E0227", "E0209", "E0208", "E0213", "E0100", "E0208", "E0206", "E0211", "E0100",
            "E0210", "E0208",
        ],
    );
}

#[test]
fn profile_gate_reports_the_outermost_unsupported_pattern() {
    check_profile(
        FileRole::Impl,
        r#"
        fn handle(r:Reply){
            let Some(v):Option<u8>=next() else{return;};
            let (a,mut b)=(v,v);
            if let Some(mut n)=next(){n+=1;}
            match r{
                Ok(Pair(x,_))|Err(E::Gone)=>a,
                Point{x:-2..=1,..}=>b,
                (1,-2..=-1)=>v,
                _=>0,
            }
        }
    "#,
        &[
            "E0121", "E0100", "E0201", "E0201", "E0100", "E0121", "E0121", "E0202", "E0201",
        ],
    );
}

#[test]
fn profile_gate_finds_element_borrows_under_field_projections() {
    check_profile(
        FileRole::Impl,
        r#"
        fn adjust(p:&Point,rows:&mut[(Point,u8)]){
            let q=Point{x:0,..*p};
            set(&mut rows[0].0.x,q.x);
        }
    "#,
        &["E0201", "E0100", "E0100", "E0213", "E0201"],
    );
}
