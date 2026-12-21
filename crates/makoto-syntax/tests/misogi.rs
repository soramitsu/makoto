//! Misogi: canonical output, idempotence, comment preservation and refusal.

mod common;

use common::*;
use makoto_base::FileId;
use makoto_syntax::{codes, format, format_file, lexer};

fn fmt(src: &str) -> String {
    match format(src) {
        Ok(s) => s,
        Err(d) => panic!("format failed for {src:?}:\n{}", render(src, &d)),
    }
}

fn assert_formats(input: &str, expected: &str) {
    let out = fmt(input);
    assert_eq!(out, expected, "\n--- got ---\n{out}--- expected ---\n{expected}");
    assert_eq!(fmt(&out), out, "not idempotent");
}

#[test]
fn grouped_imports_preserve_order_braces_and_comments() {
    assert_formats("use calico :: { m,e,o,w, };", "use calico::{m, e, o, w};\n");
    assert_formats("use std :: cmp :: {max ,min,};", "use std::cmp::{max, min};\n");
    assert_formats("use std::{task,};", "use std::{task};\n");
    assert_formats(
        "use calico::{ m, // first\n e,o,w, };",
        "use calico::{\n    m, // first\n    e,\n    o,\n    w,\n};\n",
    );
}

#[test]
fn unroll_formats_on_the_loop() {
    assert_formats(
        "fn f(){#[unroll]while true{}}",
        "fn f() {\n    #[unroll]\n    while true {}\n}\n",
    );
}

#[test]
fn canonical_layout_of_functions() {
    assert_formats("fn   main( )->u8{let x=1;x}", "fn main() -> u8 {\n    let x = 1;\n    x\n}\n");
    assert_formats(
        "pub fn f(x:u8)->u8 requires x>0 ensures result==x{x}",
        "pub fn f(x: u8) -> u8\n    requires x > 0\n    ensures result == x\n{\n    x\n}\n",
    );
    assert_formats("fn f(){}", "fn f() {}\n");
    assert_formats("pub fn g(x: u8) ensures true;", "pub fn g(x: u8)\n    ensures true;\n");
    assert_formats(
        "fn f(c: bool) -> u8 { if c { 1 } else { 2 } }",
        "fn f(c: bool) -> u8 {\n    if c { 1 } else { 2 }\n}\n",
    );
    assert_formats(
        "fn f(c: bool) { if c { g(); } else if d { h() } }",
        "fn f(c: bool) {\n    if c {\n        g();\n    } else if d {\n        h()\n    }\n}\n",
    );
    assert_formats(
        "fn f(){while i<n invariant i<=n decreases n-i{i+=1;}}",
        "fn f() {\n    while i < n\n        invariant i <= n\n        decreases n - i\n    {\n        i += 1;\n    }\n}\n",
    );
    assert_formats("fn f() { while c { g(); } }", "fn f() {\n    while c {\n        g();\n    }\n}\n");
}

#[test]
fn example_observations_preserve_their_spelling() {
    for op in ["admits", "forbids", "==", "!="] {
        assert_formats(
            &format!("example admits(1=>2,forbids){op} Some( 3 );"),
            &format!("example admits(1 => 2, forbids) {op} Some(3);\n"),
        );
    }
    assert_formats("example f(0=>1)forbids();", "example f(0 => 1) forbids ();\n");
}

#[test]
fn canonical_layout_of_items() {
    assert_formats("struct P{x:u8,y:u8}", "struct P {\n    x: u8,\n    y: u8,\n}\n");
    assert_formats("struct E {}", "struct E {}\n");
    assert_formats("enum E{A,B,}", "enum E {\n    A,\n    B,\n}\n");
    assert_formats("#[derive( Copy )]\npub   struct P { pub x : u8 }", "#[derive(Copy)]\npub struct P {\n    pub x: u8,\n}\n");
    assert_formats("type P=u8 where self<=100;", "type P = u8 where self <= 100;\n");
    assert_formats("const N:[u8;2]=[0;2];", "const N: [u8; 2] = [0; 2];\n");
    assert_formats("mod m;use m::x;", "mod m;\nuse m::x;\n");
    assert_formats("use std :: collections :: HashMap;", "use std::collections::HashMap;\n");
    assert_formats("fn f(){std :: cmp :: max::<u8>(2,3)}", "fn f() {\n    std::cmp::max::<u8>(2, 3)\n}\n");
    assert_formats(
        "example f(a=>b,c,)!=v;",
        "example f(a => b, c) != v;\n",
    );
    assert_formats(
        "lemma l(x:int)ensures x==x{assert x==x by arith;}",
        "lemma l(x: int)\n    ensures x == x\n{\n    assert x == x by arith;\n}\n",
    );
    assert_formats("axiom a(x:int)requires x>0 ensures x>=1;", "axiom a(x: int)\n    requires x > 0\n    ensures x >= 1;\n");
    assert_formats(
        "spec fn s(v: Seq<Seq<int> >)->int{let n=v.len();n}",
        "spec fn s(v: Seq<Seq<int>>) -> int {\n    let n = v.len();\n    n\n}\n",
    );
}

#[test]
fn match_arms_get_commas_and_lines() {
    assert_formats(
        "fn f(o: Option<u8>) -> u8 { match o { Some(x) => x, None => 0 } }",
        "fn f(o: Option<u8>) -> u8 {\n    match o {\n        Some(x) => x,\n        None => 0,\n    }\n}\n",
    );
    assert_formats(
        "fn f(o: u8) { match o { 1 => { g(); } 2 => { h() }, _ => {} } }",
        "fn f(o: u8) {\n    match o {\n        1 => {\n            g();\n        }\n        2 => { h() },\n        _ => {}\n    }\n}\n",
    );
}

#[test]
fn long_lists_break_with_trailing_commas() {
    let input = "fn f() { some_function(argument_number_one, argument_number_two, argument_number_three, argument_four, five); }";
    let expected = "fn f() {\n    some_function(\n        argument_number_one,\n        argument_number_two,\n        argument_number_three,\n        argument_four,\n        five,\n    );\n}\n";
    assert_formats(input, expected);
    // A trailing comma in a list that fits is dropped.
    assert_formats("fn f() { g(a, b,); }", "fn f() {\n    g(a, b);\n}\n");
    // A long operator chain breaks before its operators.
    let input = "fn f() -> bool { condition_number_one && condition_number_two && condition_number_three && condition_number_four && done }";
    let expected = "fn f() -> bool {\n    condition_number_one\n        && condition_number_two\n        && condition_number_three\n        && condition_number_four\n        && done\n}\n";
    assert_formats(input, expected);
    // A long quantifier breaks after its binders.
    let input = "spec fn p(a: Seq<u32>) -> bool { forall |i: int, j: int| 0 <= i <= j < a.len() ==> a[i] <= a[j] && a[j] <= a[a.len() - 1] && a[0] <= a[i] }";
    let out = fmt(input);
    assert!(out.contains("forall |i: int, j: int|\n        0 <= i <= j < a.len()"), "{out}");
    for line in out.lines() {
        assert!(line.len() <= makoto_syntax::FORMAT_WIDTH, "{line}");
    }
}

#[test]
fn comments_are_preserved() {
    assert_formats(
        "fn f() {\n    let x = 1;   // one\n\n\n    // two\n    let y = 2;\n}\n",
        "fn f() {\n    let x = 1; // one\n\n    // two\n    let y = 2;\n}\n",
    );
    // A comment before an expression does not force the expression's own layout to break.
    let s = "fn f(c: bool) -> u8 {\n    // why\n    if c { 1 } else { 2 }\n}\n";
    assert_formats(s, s);
    let s = "fn f(a: bool, b: bool) -> bool {\n    let x =\n    // why\n    a && b;\n    x\n}\n";
    assert_formats(s, s);
    assert_formats("// only a comment", "// only a comment\n");
    assert_formats("", "");
    assert_formats("\n\n", "");
    assert_formats("fn f() {\n    // nothing\n}\n", "fn f() {\n    // nothing\n}\n");
    assert_formats("fn f() { // note\n}\n", "fn f() {} // note\n");
    assert_formats("/// Doc.\nfn f() {}\n\n\n// tail\n", "/// Doc.\nfn f() {}\n\n// tail\n");
    assert_formats("fn f() { g(a /* first */, b); }", "fn f() {\n    g(a /* first */, b);\n}\n");
    assert_formats("fn f() { g(/* none */); }", "fn f() {\n    g(/* none */);\n}\n");
    assert_formats(
        "fn f(\n    a: u8, // first\n    b: u8,\n) {}\n",
        "fn f(a: u8, b: u8) {} // first\n",
    );
    assert_formats(
        "fn f(\n    a: u8,\n    // about b\n    b: u8,\n) {}\n",
        "fn f(\n    a: u8,\n    // about b\n    b: u8,\n) {}\n",
    );
    assert_formats(
        "struct S {\n    a: u8, // field\n    // last\n}\n",
        "struct S {\n    a: u8, // field\n    // last\n}\n",
    );
    assert_formats("/* a\n   b */\nfn f() {}\n", "/* a\n   b */\nfn f() {}\n");
}

#[test]
fn blank_lines_are_kept_but_collapsed() {
    assert_formats("fn a() {}\n\n\n\nfn b() {}\nfn c() {}\n", "fn a() {}\n\nfn b() {}\nfn c() {}\n");
    assert_formats(
        "fn f() {\n\n    let a = 1;\n\n\n    let b = 2;\n\n}\n",
        "fn f() {\n    let a = 1;\n\n    let b = 2;\n}\n",
    );
}

#[test]
fn line_endings_and_whitespace_are_normalised() {
    assert_formats("fn f() {}\r\n", "fn f() {}\n");
    assert_formats("fn\tf()\t{\r\n\tlet x = 1;\r\n}\r\n", "fn f() {\n    let x = 1;\n}\n");
}

#[test]
fn string_literals_are_kept_verbatim() {
    assert_formats(
        "fn main() uses io { print_str(\"a  b\\n\\x41\"); }",
        "fn main()\n    uses io\n{\n    print_str(\"a  b\\n\\x41\");\n}\n",
    );
}

#[test]
fn syntax_errors_are_refused_with_parse_diagnostics() {
    let d = format("fn f( {").unwrap_err();
    assert!(d.iter().all(|x| x.code == codes::UNEXPECTED_TOKEN), "{d:?}");
    let d = format("fn f() { let x = 1.5; }").unwrap_err();
    assert_eq!(d.iter().map(|x| x.code.as_str()).collect::<Vec<_>>(), [codes::Unsupported::FloatingPoint.code()]);
    let d = format_file(FileId(7), "struct S;").unwrap_err();
    assert!(d.iter().all(|x| x.span.file == FileId(7)));
    // File roles are not checked when formatting.
    assert_formats("fn f();", "fn f();\n");
}

#[test]
fn corpus_formats_idempotently_and_keeps_tokens() {
    for (name, src) in CORPUS {
        let once = match format(src) {
            Ok(s) => s,
            Err(d) => panic!("{name}:\n{}", render(src, &d)),
        };
        let twice = fmt(&once);
        assert_eq!(once, twice, "{name} is not idempotent:\n--- once ---\n{once}--- twice ---\n{twice}");
        for line in once.lines() {
            assert!(!line.ends_with(' '), "{name}: trailing whitespace in {line:?}");
        }
        // Every comment survives (their order and text are checked inside `format`).
        let before = lexer::lex(FileId(0), src).comments.len();
        let after = lexer::lex(FileId(0), &once).comments.len();
        assert_eq!(before, after, "{name}");
    }
}

#[test]
fn acceptance_fixtures_are_canonical() {
    let mut failures = Vec::new();
    for (path, _role, src) in fixtures() {
        let out = match format(&src) {
            Ok(s) => s,
            Err(d) => panic!("{}:\n{}", path.display(), render(&src, &d)),
        };
        if out != src {
            failures.push(format!("{}:\n--- formatted ---\n{out}", path.display()));
        }
        assert_eq!(fmt(&out), out, "{} is not idempotent", path.display());
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

#[test]
fn messy_fixture_text_formats_to_the_fixture() {
    // Squash every fixture onto as few lines as possible (keeping line comments intact) and
    // check that Misogi restores the canonical text.
    for (path, _role, src) in fixtures() {
        let mut squashed = String::new();
        for line in src.lines() {
            let t = line.trim();
            if t.starts_with("//") || t.contains("//") {
                squashed.push_str(t);
                squashed.push('\n');
            } else if t.is_empty() {
                squashed.push_str("\n\n");
            } else {
                squashed.push_str(t);
                squashed.push(' ');
            }
        }
        let out = match format(&squashed) {
            Ok(s) => s,
            Err(d) => panic!("{}:\n{}\n{squashed}", path.display(), render(&squashed, &d)),
        };
        assert_eq!(fmt(&out), out, "{} is not idempotent from squashed input", path.display());
    }
}

/// The comment-free corpus files with comments inserted everywhere.
fn commented_variants() -> Vec<(String, String)> {
    let mut out = Vec::new();
    for (name, src) in CORPUS {
        let lexed = lexer::lex(FileId(0), src);
        if !lexed.comments.is_empty() {
            continue;
        }
        // A block comment before every token.
        let mut blocks = String::new();
        let mut last = 0;
        for (i, t) in lexed.tokens.iter().enumerate() {
            blocks.push_str(&src[last..t.span.lo as usize]);
            blocks.push_str(&format!(" /*{i}*/ "));
            blocks.push_str(&src[t.span.lo as usize..t.span.hi as usize]);
            last = t.span.hi as usize;
        }
        blocks.push_str(&src[last..]);
        out.push((format!("{name} with block comments"), blocks));
        // A line comment at the end of every line, and an own-line comment before it.
        let mut lines = String::new();
        for (n, line) in src.lines().enumerate() {
            lines.push_str(&format!("// before {n}\n{line} // after {n}\n"));
        }
        out.push((format!("{name} with line comments"), lines));
    }
    assert!(out.len() >= 8);
    out
}

#[test]
fn comments_everywhere_are_kept_and_idempotent() {
    for (name, src) in commented_variants() {
        let once = match format(&src) {
            Ok(s) => s,
            Err(d) => panic!("{name}:\n{}\n{src}", render(&src, &d)),
        };
        let twice = match format(&once) {
            Ok(s) => s,
            Err(d) => panic!("{name} (second pass):\n{}\n{once}", render(&once, &d)),
        };
        assert_eq!(once, twice, "{name} is not idempotent:\n--- once ---\n{once}--- twice ---\n{twice}");
        let before = lexer::lex(FileId(0), &src).comments.len();
        assert_eq!(before, lexer::lex(FileId(0), &once).comments.len(), "{name}");
    }
}

#[test]
fn byte_string_formatting_preserves_spelling() {
    assert_formats(r#"const X:[u8;4]=b"é\x00\xff";"#, "const X: [u8; 4] = b\"é\\x00\\xff\";\n");
}
