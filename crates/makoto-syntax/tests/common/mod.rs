//! Helpers and the positive corpus shared by the integration tests.
#![allow(dead_code)]

use makoto_base::{Diagnostics, FileId, SourceMap};
use makoto_syntax::ast::{ExprKind, ItemKind, StmtKind};
use makoto_syntax::{debug, parse_file, FileRole};
use std::path::{Path, PathBuf};

pub fn render(src: &str, d: &Diagnostics) -> String {
    let mut sm = SourceMap::new();
    sm.add("test.mkt", src);
    d.render(&sm)
}

/// Parse a whole file; it must have no diagnostic. Returns the compact S-expression.
pub fn ok(role: FileRole, src: &str) -> String {
    let (f, d) = parse_file(FileId(0), role, src);
    assert!(d.is_empty(), "unexpected diagnostics for {src:?}:\n{}", render(src, &d));
    debug::file_sexp(&f, false).compact()
}

/// The codes of the diagnostics of a whole file.
pub fn errs(role: FileRole, src: &str) -> Vec<String> {
    let (_, d) = parse_file(FileId(0), role, src);
    d.iter().map(|x| x.code.clone()).collect()
}

/// A specification expression, as the body of a spec function.
pub fn spec_expr(src: &str) -> String {
    let file = format!("spec fn t() -> bool {{ {src} }}");
    let (f, d) = parse_file(FileId(0), FileRole::Spec, &file);
    assert!(d.is_empty(), "unexpected diagnostics for {src:?}:\n{}", render(&file, &d));
    let ItemKind::SpecFn(sf) = &f.items[0].kind else { panic!("not a spec fn") };
    let ExprKind::Block(b) = &sf.body.as_ref().expect("body").expr.kind else { panic!("body is not a block") };
    debug::print_expr(b.tail.as_ref().expect("tail"), false)
}

/// The codes of the diagnostics of a specification expression.
pub fn spec_errs(src: &str) -> Vec<String> {
    errs(FileRole::Spec, &format!("spec fn t() -> bool {{ {src} }}"))
}

/// An executable expression, as the initializer of a `let`.
pub fn exec_expr(src: &str) -> String {
    let file = format!("fn t() {{ let v = {src}; }}");
    let (f, d) = parse_file(FileId(0), FileRole::Impl, &file);
    assert!(d.is_empty(), "unexpected diagnostics for {src:?}:\n{}", render(&file, &d));
    let ItemKind::Fn(func) = &f.items[0].kind else { panic!("not a fn") };
    let StmtKind::Let(l) = &func.body.as_ref().expect("body").stmts[0].kind else { panic!("not a let") };
    debug::print_expr(&l.init, false)
}

/// The first statement of an executable function body.
pub fn exec_stmt(src: &str) -> String {
    let file = format!("fn t() {{ {src} }}");
    let (f, d) = parse_file(FileId(0), FileRole::Impl, &file);
    assert!(d.is_empty(), "unexpected diagnostics for {src:?}:\n{}", render(&file, &d));
    // (file impl (item (fn t (params) (body (block STMT …)))))
    let s = debug::file_sexp(&f, false);
    let block = nth_child(&nth_child(&nth_child(&nth_child(&s, 2), 1), 3), 1);
    child_text(&block, 1)
}

/// The body block of `fn t() <block>`.
pub fn exec_block(block: &str) -> String {
    let file = format!("fn t() -> u8 {block}");
    let (f, d) = parse_file(FileId(0), FileRole::Impl, &file);
    assert!(d.is_empty(), "unexpected diagnostics for {block:?}:\n{}", render(&file, &d));
    let s = debug::file_sexp(&f, false);
    // (file impl (item (fn t (params) (ret u8) (body BLOCK))))
    let body = nth_child(&nth_child(&nth_child(&s, 2), 1), 4);
    child_text(&body, 1)
}

/// The codes of the diagnostics of `fn t() { <src> }`.
pub fn exec_errs(src: &str) -> Vec<String> {
    errs(FileRole::Impl, &format!("fn t() {{ {src} }}"))
}

fn nth_child(s: &debug::SExp, n: usize) -> debug::SExp {
    match s {
        debug::SExp::List(v) => v[n].clone(),
        debug::SExp::Atom(a) => panic!("atom {a}"),
    }
}

fn child_text(s: &debug::SExp, n: usize) -> String {
    nth_child(s, n).compact()
}

/// Every fixture file under `tests/fixtures`, sorted, with its role.
pub fn fixtures() -> Vec<(PathBuf, FileRole, String)> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures");
    let mut out = Vec::new();
    let mut packages: Vec<_> = std::fs::read_dir(&root).expect("fixtures").map(|e| e.unwrap().path()).collect();
    packages.sort();
    for pkg in packages {
        let mut files: Vec<_> =
            std::fs::read_dir(pkg.join("src")).expect("src").map(|e| e.unwrap().path()).collect();
        files.sort();
        for f in files {
            let name = f.file_name().unwrap().to_str().unwrap().to_string();
            let (role, _) = FileRole::from_path(&name).expect("a .mkt file");
            let text = std::fs::read_to_string(&f).expect("utf-8");
            out.push((f, role, text));
        }
    }
    out
}

/// Positive corpus: files that parse without diagnostics (name, source). Together they use
/// every production of the 0.1 grammar.
pub const CORPUS: &[(&str, &str)] = &[
    (
        "items.mkt",
        r#"mod util;
use util::helper;

/// A point.
#[derive(Copy)]
pub struct Point {
    pub x: i32,
    y: i32,
}

struct Empty {}

enum Color { Red, Green, Blue }

type Byte = u8;
type Percentage = u8 where self <= 100;
pub const LIMIT: u32 = 1_000;
const MASK: u8 = 0xF0 | 0x0F;
const ORIGIN: Point = Point { x: 0, y: 0 };
const TABLE: [u16; 4] = [1, 2, 3, 4,];
const ZEROS: [u8; 8] = [0; 8];

fn signature(ghost g: int, x: &mut u8, ys: &[u32], zs: &mut [u64], p: &Point, q: &mut [u8; 4]) -> bool
    requires g >= 0
    ensures result == (x == old(x))
    decreases g
    uses io
{
    true
}

#[test]
fn a_test() {}

example signature(0, 1 => 1, [], [], ORIGIN, [0; 4] => [0; 4]) == true;
"#,
    ),
    (
        "interface.spec.mkt",
        r#"use other::thing;

pub spec fn double(x: int) -> int {
    let y = x + x;
    let z: int = y;
    z
}

spec fn pick(b: bool, s: Seq<u8>) -> Option<u8>
    requires s.len() > 0
    decreases s.len()
{
    if b { Some(s[0]) } else { None }
}

pub fn incr(x: &mut u32, ghost step: nat)
    requires x < u32::MAX
    ensures x == old(x) + 1;

pub fn unit_fn()
    ensures true;

pub fn search(data: &[u32], target: u32) -> Option<usize>
    ensures match result {
        Some(k) => k < data.len() && data[k] == target,
        None => forall |i in 0..data.len()| data[i] != target,
    };

pub struct Pair { a: u8, b: u8 }
enum Two { One, Other }
type Small = u8 where self < 10 && self != 3;
const TEN: u8 = 10;

example incr(1 => 2, 0);
example incr(1 => 3, 0) != ();
example unit_fn();
example other::f(a => b, c,) != v;
example pick(true, Seq::empty().push(3)) == Some(3);
example search([1, 3, 5], 3) == Some(1);
"#,
    ),
    (
        "lemmas.proof.mkt",
        r#"use m::sum;

lemma push_sum(s: Seq<u64>, v: u64)
    requires s.len() >= 0
    ensures sum(s.push(v)) == sum(s) + v
    decreases s.len()
{
    let n = s.len();
    let t: Seq<u64> = s.subrange(0, n);
    assert t == s by auto;
    assert n >= 0 by arith;
    assert v & 1 <= 1 by bits;
    assert sum(Seq::empty()) == 0 by compute;
    assert sum(s) >= 0 by unfold(sum, m::sum);
    assert forall |i: int| 0 <= i < n ==> s[i] == t[i] by {
        assert s[i] == t[i];
    };
    push_sum(s.subrange(0, 0), v);
    m::other(s, v,);
    if n == 0 {
        assume false;
    } else if n == 1 {
        assert true;
    } else {
        assert n > 1;
    }
    match s.len() {
        0 => {
            assert n == 0;
        }
        _ => {}
    }
}

axiom positive_square(x: int)
    requires x > 0
    ensures x * x > 0;

spec fn identity(x: int) -> int {
    x
}
"#,
    ),
    (
        "statements.mkt",
        r#"fn statements(a: &mut [u32], n: usize) -> u32
    uses io
{
    let x = 1;
    let mut y: u32 = 2;
    ghost let g = y + 1;
    ghost let h: int = g;
    y = y + 1;
    y += 1;
    y -= 1;
    y *= 2;
    y /= 2;
    y %= 7;
    y &= 0xFF;
    y |= 1;
    y ^= 3;
    y <<= 1;
    y >>= 1;
    a[0] = y;
    a[n - 1] += 1;
    print_uint(y as u64);
    print_str("hello\n\x41");
    println();
    if y > 3 {
        y = 3;
    }
    if y == 0 {
        return 0;
    } else if y == 1 {
        return 1;
    } else {
        y = y - 1;
    }
    match y {
        0 => {
            y = 1;
        }
        1 => {}
        _ => {}
    }
    {
        let z = y;
        y = z;
    }
    while y < 10
        invariant y <= 10
        decreases 10 - y
    {
        y += 1;
    }
    assert y == 10;
    assume y >= 0;
    proof {
        assert y == 10;
    }
    let s = S { a: 1, b: [0; 2] };
    let t = s.b[1];
    let o: Option<u8> = None;
    let p = Some(5u8);
    let q = match p {
        Some(v) => v,
        None => 0,
    };
    let w = if q > 2 { q } else { 2 };
    let neg = -128i8;
    let big = u64::MAX;
    let len = a.len();
    let c = x as% u8;
    let d = (x << 2) <<% 1;
    let e = x +% 1 -% 2 *% 3;
    let unit = ();
    helper(&mut y, &s, &s.a, ghost_arg(forall |i: int| i == i));
    if y == 0 {
        unreachable;
    }
    return y;
}
"#,
    ),
    (
        "expressions.mkt",
        r#"fn exprs(x: i32, s: &[u8]) -> bool
    requires x >= i32::MIN && x <= i32::MAX
    requires 0 <= x < 100
    ensures result <==> (x > 0) == (x >= 1)
    ensures forall |i in 0..s.len(), j in i..s.len()| s[i] <= s[j] ==> true
    ensures exists |k: int| k * 2 == x || k * 2 + 1 == x
    ensures forall |i in 0..(s.len() | 1)| i >= 0
    ensures forall |m: Seq<Seq<int>>| m.len() >= 0
    ensures old(s).len() == s.len()
    ensures s.update(0, 1).subrange(0, 1).concat(Seq::empty()).push(2).len() >= 0
    ensures x as int + 1 > x
    ensures !!true && -x == 0 - x
    ensures ({ let y = x; y == x })
{
    x > 0
}
"#,
    ),
    (
        "patterns.mkt",
        r#"fn pats(o: Option<u8>, c: Color, n: i8, b: bool) -> u8 {
    let r = match o {
        Some(x) => x,
        Some(_) => 0,
        None => 1,
    };
    let s = match c {
        Color::Red => 1,
        Color::Green => { 2 }
        Color::Blue => 3
    };
    let t = match n {
        -128 => 0,
        0 => 1,
        0x10i8 => 2,
        _ => 3,
    };
    match b {
        true => r,
        false => s + t,
    }
}
"#,
    ),
    (
        "comments.mkt",
        r#"// Leading file comment.

/* Block comment
   spanning lines */

/// Doc for f.
/// Second line.
fn f(
    a: u8, // trailing on a
    // own line before b
    b: u8,
) -> u8 {
    // first statement comment
    let x = a + b;   // trailing
    /* inline */ let y = x;


    // after blank lines
    let z = g(x, /* mid */ y);
    let w = h(
        x, // after x
        y
    );
    y // tail comment
}

struct S {
    a: u8, // field comment
    // last
}

fn empty() {
    // nothing here
}

fn h(a: u8, b: u8) -> u8 { a /* trailing block */ }

// Dangling at end.
"#,
    ),
];
