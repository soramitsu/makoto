use super::*;

fn assert_canonical(role: FileRole, source: &str, expected: &str) {
    let file = FileId(17);
    let before = parser::parse(file, Some(role), source);
    assert!(before.diags.is_empty(), "{:?}\n{source}", before.diags);
    let formatted = format_file(file, source).unwrap();
    assert_eq!(formatted, expected);
    let after = parser::parse(file, Some(role), &formatted);
    assert!(after.diags.is_empty(), "{:?}", after.diags);
    assert_eq!(debug::file_sexp(&before.file, false), debug::file_sexp(&after.file, false));
    assert_eq!(format_file(file, &formatted).unwrap(), formatted);
}

#[test]
fn formats_implementation_interface_and_proof_files() {
    for (role, input, expected) in [
        (
            FileRole::Impl,
            concat!(
                "mod wire;use wire::emit;\n\n",
                "#[derive(Copy)]pub struct Packet{pub bytes:[u8;2],tag:wire::Tag}\n\n\n",
                "enum Tag{Empty,Full}\ntype Count=u8 where self<=2;\nconst MAGIC:[u8;2]=b\"é\";",
            ),
            r#"mod wire;
use wire::emit;

#[derive(Copy)]
pub struct Packet {
    pub bytes: [u8; 2],
    tag: wire::Tag,
}

enum Tag {
    Empty,
    Full,
}
type Count = u8 where self <= 2;
const MAGIC: [u8; 2] = b"é";
"#,
        ),
        (
            FileRole::Impl,
            concat!(
                "#[inline(always)]fn fill(dst:&mut[u8],p:&Packet,ghost n:nat)->()",
                "requires n<=dst.len()ensures dst.len()==old(dst).len()uses io{",
                "ghost let before:Seq<u8>=dst;let mut i:usize=0;",
                "#[unroll]while i<n invariant i<=n decreases n-i{dst[i]=p.bytes[i];i+=1;}",
                "emit(&mut dst,&p.tag);print_str(\"ok\\n\");return;}",
            ),
            r#"#[inline(always)]
fn fill(dst: &mut [u8], p: &Packet, ghost n: nat) -> ()
    requires n <= dst.len()
    ensures dst.len() == old(dst).len()
    uses io
{
    ghost let before: Seq<u8> = dst;
    let mut i: usize = 0;
    #[unroll]
    while i < n
        invariant i <= n
        decreases n - i
    {
        dst[i] = p.bytes[i];
        i += 1;
    }
    emit(&mut dst, &p.tag);
    print_str("ok\n");
    return;
}
"#,
        ),
        (
            FileRole::Spec,
            concat!(
                "pub spec fn ready(s:Seq<Option<u8> >)->bool{",
                "let t=s.update(0,Some(1)).subrange(0,1).concat(Seq::empty()).push(None);",
                "forall|i in 0..(t.len()|1),v:int|0<=i<v==>t[i]!=None}\n\n",
                "pub fn advance(s:&mut[u8;2])->Option<u8>ensures result==Some(s[0]);",
                "example advance([0;2]=>[1,0],)==Some(1);example advance([1;2])!=None;",
            ),
            r#"pub spec fn ready(s: Seq<Option<u8>>) -> bool {
    let t = s.update(0, Some(1)).subrange(0, 1).concat(Seq::empty()).push(None);
    forall |i in 0..(t.len() | 1), v: int| 0 <= i < v ==> t[i] != None
}

pub fn advance(s: &mut [u8; 2]) -> Option<u8>
    ensures result == Some(s[0]);
example advance([0; 2] => [1, 0]) == Some(1);
example advance([1; 2]) != None;
"#,
        ),
        (
            FileRole::Proof,
            concat!(
                "axiom nonnegative(n:nat)ensures n>=0;\n\n",
                "lemma pick(o:Option<int>,b:bool)ensures true{let fallback:int= -1;match o{",
                "Some(v)=>{if b{m::nonnegative(v,);}else if v==fallback{assert true by compute;}",
                "else{assume v!=fallback;}},None=>{assert true by{assert true by unfold(ok,m::ok);};}}}",
            ),
            r#"axiom nonnegative(n: nat)
    ensures n >= 0;

lemma pick(o: Option<int>, b: bool)
    ensures true
{
    let fallback: int = -1;
    match o {
        Some(v) => {
            if b {
                m::nonnegative(v);
            } else if v == fallback {
                assert true by compute;
            } else {
                assume v != fallback;
            }
        },
        None => {
            assert true by {
                assert true by unfold(ok, m::ok);
            };
        }
    }
}
"#,
        ),
    ] {
        assert_canonical(role, input, expected);
    }
}

#[test]
fn wraps_lists_at_the_character_limit_including_the_closing_tokens() {
    // The multibyte literal fills the line up to its final semicolon.
    let overhead = r#"    print_str("");"#.len();
    for (n, wraps) in [(WIDTH - overhead, false), (WIDTH - overhead + 1, true)] {
        let value = "é".repeat(n);
        let source = format!("fn f(){{print_str(\"{value}\",);}}");
        let body = if wraps {
            format!("    print_str(\n        \"{value}\",\n    );")
        } else {
            format!("    print_str(\"{value}\");")
        };
        assert_canonical(FileRole::Impl, &source, &format!("fn f() {{\n{body}\n}}\n"));
    }
}

#[test]
fn preserves_trivia_at_call_and_match_boundaries() {
    let input = concat!(
        "/// dispatch\t\r\nfn dispatch(x:Option<u8>)->u8{match x{\r\n",
        "Some(_)=>{pick(\r\n// preferred\r\n1,\r\n// fallback\r\n2,\r\n)}, // tried\t\r\n",
        "\r\n\r\nNone=>0 /* byte\r\nzero */\r\n}}",
    );
    let expected = r#"/// dispatch
fn dispatch(x: Option<u8>) -> u8 {
    match x {
        Some(_) => {
            pick(
                // preferred
                1,
                // fallback
                2,
            )
        }, // tried

        None => 0 /* byte
zero */,
    }
}
"#;
    assert_canonical(FileRole::Impl, input, expected);
}

#[test]
fn consistency_check_detects_documentation_attached_to_a_different_item() {
    let file = FileId(8);
    let original = "/// Removes the first element.\nfn pop() {}\nfn clear() {}";
    let changed = "fn pop() {}\n/// Removes the first element.\nfn clear() {}";
    let parsed = parser::parse(file, None, original);
    let errors = verify(file, original, &parsed, changed).unwrap_err().into_vec();
    let [error] = errors.as_slice() else { panic!("{errors:?}") };
    assert_eq!(error.code, codes::FORMATTER_INTERNAL);
    assert_eq!(error.span, Span::new(file, 0, 0));
    assert!(error.message.contains("syntax tree"), "{error:?}");
}

#[test]
fn sequence_method_trailing_commas_are_syntax_errors() {
    let file = FileId(8);
    for suffix in ["push(1,)", "concat(s,)", "update(0, 1,)", "subrange(0, 1,)"] {
        let source = format!("spec fn f(s: Seq<int>) -> Seq<int> {{ s.{suffix} }}");
        let close = source.find(",)").unwrap() as u32 + 1;
        let errors = format_file(file, &source).unwrap_err().into_vec();
        assert!(
            errors.iter().any(|error| {
                error.code == codes::UNEXPECTED_TOKEN
                    && error.span == Span::new(file, close, close + 1)
            }),
            "{source}: {errors:?}",
        );
    }

    assert_canonical(
        FileRole::Spec,
        "spec fn f(s: Seq<int>) -> Seq<int> { s.push(g(1,)) }",
        "spec fn f(s: Seq<int>) -> Seq<int> {\n    s.push(g(1))\n}\n",
    );
}

#[test]
fn keeps_branches_and_match_arms_separate_from_their_continuations() {
    for (source, expected) in [
        (
            "fn select(tag:Tag,n:i8)->i8{if tag==Tag::Empty{return i8::MIN;}else if n==0{return 1;}match n{-1=>{0} -2=>-1,_=>n}+1}",
            r#"fn select(tag: Tag, n: i8) -> i8 {
    if tag == Tag::Empty {
        return i8::MIN;
    } else if n == 0 {
        return 1;
    }
    match n {
        -1 => { 0 }
        -2 => -1,
        _ => n,
    }
        + 1
}
"#,
        ),
        (
            "fn key(tag:Tag,b:bool)->u8{let code=match tag{Tag::Empty=>0,Tag::Full=>1};match b{true=>if code!=0{code}else{2},false=>{unreachable}}}",
            r#"fn key(tag: Tag, b: bool) -> u8 {
    let code = match tag {
        Tag::Empty => 0,
        Tag::Full => 1,
    };
    match b {
        true => if code != 0 { code } else { 2 },
        false => { unreachable }
    }
}
"#,
        ),
        (
            "fn finish(){proof{assert 1+1==2 by arith;assert 7&3==3 by bits;assert true by auto;}assume true;return ();}",
            r#"fn finish() {
    proof {
        assert 1 + 1 == 2 by arith;
        assert 7 & 3 == 3 by bits;
        assert true by auto;
    }
    assume true;
    return ();
}
"#,
        ),
    ] {
        assert_canonical(FileRole::Impl, source, expected);
    }
}
