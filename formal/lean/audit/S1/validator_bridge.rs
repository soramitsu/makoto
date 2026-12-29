//! Compare all four graph checks and linear and Copy types with the Rust validator.
//! The edited copies exercise is_linear and is_copy without asking whether
//! the changed declarations still define valid programs.
//! For functions and lemmas, retain one source body and add a single
//! return edge. The diagnostic E0910 is the observable. Other diagnostics
//! on incomplete programs are expected. Unchanged inputs must pass all
//! validation checks. Specification and predicate tables are public.
use makoto_base::Span;
use makoto_core::{
    FnId, GhostKind, GhostStmt, LemmaId, Program, Site, Spec, SpecKind, StructDef, Ty, TypeDef,
    TypeId,
};
use makoto_validate::{
    build::{call, s_coerce},
    dependencies::spec_dependencies,
    predicate_cycles::predicate_dependencies,
    validate,
    validate::{is_copy, is_linear, E_CALL_GRAPH},
};
use std::{collections::BTreeMap, env, fs, io, process};

type Rows = BTreeMap<(String, String, usize), Vec<usize>>;

fn diagnosed(p: &Program, text: &str) -> bool {
    validate(p)
        .err()
        .unwrap_or_default()
        .iter()
        .any(|d| d.code == E_CALL_GRAPH && d.message.contains(text))
}

fn compare(rows: &mut Rows, family: &str, p: &Program, i: usize, actual: Vec<usize>) {
    let expected = rows
        .remove(&(family.to_owned(), p.package.clone(), i))
        .expect("missing declaration row");
    if actual != expected {
        let j = actual
            .iter()
            .find(|j| !expected.contains(j))
            .or_else(|| expected.iter().find(|j| !actual.contains(j)))
            .expect("row contains a duplicate or is out of order");
        eprintln!("{family} row mismatch {} {i} {j}", p.package);
        process::exit(2);
    }
}

fn functions(rows: &mut Rows, p: &Program) -> (usize, usize) {
    const DIAG: &str = "function call cycle through more than one item: ";
    let mut q = p.clone();
    for f in &mut q.fns {
        f.body = None;
    }
    let mut pairs = 0;
    let mut mutations = 0;
    for i in 0..p.fns.len() {
        // Relocate the source body to a fresh slot. An original self
        // call can now be observed as a two-vertex cycle, too.
        let source = q.fns.len();
        q.fns.push(p.fns[i].clone());
        let mut row = Vec::new();
        for j in (0..p.fns.len()).rev() {
            q.fns[j].body = Some(vec![call(None, FnId(source as u32), vec![])]);
            if diagnosed(&q, DIAG) {
                row.push(j);
                if i != j {
                    // Restore all bodies except the new reverse edge.
                    let mut edited = p.clone();
                    edited.fns[j].body = Some(vec![call(None, FnId(i as u32), vec![])]);
                    assert!(
                        diagnosed(&edited, DIAG),
                        "unreported cycle {} {i} {j}",
                        p.package
                    );
                    mutations += 1;
                }
            }
            q.fns[j].body = None;
            pairs += 1;
        }
        q.fns.pop();
        compare(rows, "function", p, i, row);
    }
    (pairs, mutations)
}

fn lemmas(rows: &mut Rows, p: &Program) -> usize {
    let mut q = p.clone();
    for l in &mut q.lemmas {
        l.body = None;
    }
    let mut pairs = 0;
    for i in 0..p.lemmas.len() {
        let source = q.lemmas.len();
        q.lemmas.push(p.lemmas[i].clone());
        let mut row = Vec::new();
        for j in (0..p.lemmas.len()).rev() {
            q.lemmas[j].body = Some(vec![GhostStmt {
                kind: GhostKind::LemmaCall {
                    lemma: LemmaId(source as u32),
                    args: vec![],
                },
                site: Site(0),
                span: Span::DUMMY,
            }]);
            if diagnosed(&q, "lemma call cycle through more than one item: ") {
                row.push(j);
            }
            q.lemmas[j].body = None;
            pairs += 1;
        }
        q.lemmas.pop();
        compare(rows, "lemma", p, i, row);
    }
    pairs
}

fn declarations(rows: &mut Rows, p: &Program) -> (usize, usize) {
    let mut measures = 0;
    let mut coercions = 0;
    for (i, deps) in spec_dependencies(p).into_iter().enumerate() {
        compare(rows, "spec", p, i, deps.into_iter().rev().collect());
        if p.spec_fns[i].recursive && !p.spec_fns[i].decreases.is_empty() {
            let mut edited = p.clone();
            edited.spec_fns[i].decreases.clear();
            // Only exercised for measured bodies with actual self calls.
            if spec_dependencies(&edited)[i].contains(&i) {
                assert!(diagnosed(
                    &edited,
                    "cyclic specification dependency outside direct body recursion"
                ));
                measures += 1;
            }
        }
    }
    for (i, deps) in predicate_dependencies(p).into_iter().enumerate() {
        compare(rows, "predicate", p, i, deps.into_iter().rev().collect());
        let mut edited = p.clone();
        if let TypeDef::Refine(r) = &mut edited.types[i] {
            let value = Spec {
                kind: SpecKind::SelfValue,
                ty: r.base.clone(),
                span: Span::DUMMY,
            };
            r.pred = s_coerce(value, Ty::Refined(TypeId(i as u32)));
            assert!(predicate_dependencies(&edited)[i].contains(&i));
            assert!(diagnosed(
                &edited,
                "a coercion re-enters its own refinement predicate"
            ));
            coercions += 1;
        }
    }
    (measures, coercions)
}

fn classifications(
    rows: &mut Rows,
    p: &Program,
    names: (&str, &str),
    edit: fn(&mut StructDef),
    test: fn(&Program, &Ty) -> bool,
) -> (usize, usize, usize) {
    let mut changed = p.clone();
    for ty in &mut changed.types {
        if let TypeDef::Struct(record) = ty {
            edit(record);
        }
    }
    let (mut count, mut original, mut edited) = (0, 0, 0);
    for (i, f) in p.fns.iter().enumerate() {
        let mut first = Vec::new();
        let mut second = Vec::new();
        let types = f
            .locals
            .iter()
            .map(|d| &d.ty)
            .chain(std::iter::once(&f.ret));
        for (j, ty) in types.enumerate() {
            count += 1;
            if test(p, ty) {
                first.push(j);
                original += 1;
            }
            if test(&changed, ty) {
                second.push(j);
                edited += 1;
            }
        }
        first.reverse();
        second.reverse();
        compare(rows, names.0, p, i, first);
        compare(rows, names.1, p, i, second);
    }
    (count, original, edited)
}

fn main() {
    let mut rows = Rows::new();
    for line in io::stdin().lines() {
        let line = line.unwrap();
        let mut words = line.split_whitespace();
        let family = words.next().unwrap().to_owned();
        let name = words.next().unwrap().to_owned();
        let i: usize = words.next().unwrap().parse().unwrap();
        let edges = words.map(|w| w.parse::<usize>().unwrap()).collect();
        assert!(
            rows.insert((family, name, i), edges).is_none(),
            "duplicate row"
        );
    }
    let (mut packages, mut function_count, mut lemma_count) = (0, 0, 0);
    let (mut function_pairs, mut lemma_pairs, mut mutations) = (0, 0, 0);
    let (mut specs, mut types, mut measures, mut coercions) = (0, 0, 0, 0);
    let (mut positions, mut linear, mut marked) = (0, 0, 0);
    let (mut copies, mut flipped) = (0, 0);
    for path in env::args().skip(1) {
        let p: Program = serde_json::from_slice(&fs::read(&path).unwrap()).unwrap();
        // Preserve the legacy scratch rule for 0.1 programs in this corpus.
        validate(&p).unwrap();
        let (count, original, edited) = classifications(
            &mut rows,
            &p,
            ("linear", "marked"),
            |r| r.linear = true,
            is_linear,
        );
        positions += count;
        linear += original;
        marked += edited;
        let (again, original, edited) = classifications(
            &mut rows,
            &p,
            ("copy", "flipped"),
            |r| r.copy = !r.copy,
            is_copy,
        );
        assert_eq!(count, again);
        copies += original;
        flipped += edited;
        let (pairs, edits) = functions(&mut rows, &p);
        function_pairs += pairs;
        mutations += edits;
        lemma_pairs += lemmas(&mut rows, &p);
        let (removed, added) = declarations(&mut rows, &p);
        measures += removed;
        coercions += added;
        packages += 1;
        function_count += p.fns.len();
        lemma_count += p.lemmas.len();
        specs += p.spec_fns.len();
        types += p.types.len();
    }
    assert!(rows.is_empty(), "unknown reference rows");
    println!("Rust E0901: {positions} local and return types, {copies} Copy, {flipped} with flags flipped");
    println!("Rust E0925: {positions} local and return types, {linear} linear, {marked} with structs marked");
    println!("Rust E0910: {packages} programs, {function_count} functions, {function_pairs} pairs, {mutations} reverse edges refused");
    println!("Verified {lemma_count} lemmas, {lemma_pairs} lemma pairs, {specs} specification rows and {types} predicate rows");
    println!("Rejected {measures} missing decreases and {coercions} predicate self-dependency");
}
