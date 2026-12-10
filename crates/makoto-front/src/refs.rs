//! Source-written references, for the driver's dependency rules (`kotowari/05-toolchain.md`
//! §3.2). Observation only: they are collected beside resolution and nothing the checker
//! decides reads them, so they change nothing that is accepted, lowered or digested.
//!
//! An occurrence is a written name at one span that resolution allowed ([`Env::check_access`]):
//! a `use` item, a qualified `m::x` in any position, and an unqualified name that resolves to an
//! item (through an import or in its own module). Resolution that runs again — a contract and
//! its implementation, a probe for type inference, a definition forced from a use — records
//! the occurrence once. Locals, fields and variants selected on a value or through a resolved
//! name, inferred types, built-ins and the linked-module declarations the driver supplies are
//! not references. A `mod name;` item of the root is listed separately.

use crate::env::{Def, Env, TypeSrc};
use crate::load::Loaded;
use makoto_base::{FileId, Span};
use makoto_core::QName;
use makoto_syntax::ast::{self, FileRole};
use std::collections::BTreeMap;

/// What an item is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ItemKind {
    Function,
    SpecFunction,
    /// A lemma or an axiom.
    Lemma,
    Struct,
    Enum,
    /// A transparent type alias: it denotes its target.
    Alias,
    /// A refinement alias (`type T = B where …`).
    Refinement,
    Constant,
}

/// An item of the checked program.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Item {
    pub name: QName,
    pub kind: ItemKind,
    pub public: bool,
}

/// Where in its file a reference is written.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Site {
    /// A `use` item.
    Use,
    /// An `example` item.
    Example,
    /// The declaration of item `i` of [`References::items`]: everything but an executable
    /// function body or a lemma's proof block.
    Declaration(usize),
    /// The body of function `i` or the proof block of lemma `i`.
    Body(usize),
    /// Outside every item (not produced by a well-formed package; kept so that no reference
    /// is dropped).
    Other,
}

/// One occurrence of a written name that resolved to an item.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Reference {
    /// The module the reference is written in.
    pub module: String,
    /// The role of the file it is written in.
    pub role: FileRole,
    pub span: Span,
    /// The top-level item it is written in (`span` itself for [`Site::Other`]).
    pub item_span: Span,
    pub site: Site,
    /// The item it resolves to, an index in [`References::items`].
    pub target: usize,
}

/// A `mod name;` item of the root module.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ModDeclaration {
    pub module: String,
    pub span: Span,
}

/// Every item and every reference of a checked package.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct References {
    /// Functions, spec functions, lemmas and axioms, types, constants, each group in table
    /// order.
    pub items: Vec<Item>,
    /// Ascending by span.
    pub references: Vec<Reference>,
    /// In module order.
    pub declarations: Vec<ModDeclaration>,
}

/// The index of `def` in [`References::items`].
fn index(env: &Env, def: Def) -> usize {
    let (f, s, l, t) = (env.fns.len(), env.spec_fns.len(), env.lemmas.len(), env.types.len());
    match def {
        Def::Fn(i) => i,
        Def::SpecFn(i) => f + i,
        Def::Lemma(i) => f + s + i,
        Def::Type(i) => f + s + l + i,
        Def::Const(i) => f + s + l + t + i,
    }
}

pub(crate) fn collect(env: &Env, loaded: &Loaded) -> References {
    let mut items = Vec::new();
    // The item each top-level source item declares, by its span.
    let mut declared: BTreeMap<Span, usize> = BTreeMap::new();
    let mut push = |def: Def, kind: ItemKind, spans: &[Span], items: &mut Vec<Item>| {
        let at = items.len();
        items.push(Item { name: QName::new(env.module_name(env.def_module(def)), def_name(env, def)), kind, public: env.def_public(def) });
        for s in spans {
            declared.insert(*s, at);
        }
    };
    for (i, f) in env.fns.iter().enumerate() {
        let spans: Vec<Span> = f.decl.iter().map(|d| d.0.item.span).chain(f.imp.iter().map(|d| d.0.item.span)).collect();
        push(Def::Fn(i), ItemKind::Function, &spans, &mut items);
    }
    for (i, f) in env.spec_fns.iter().enumerate() {
        push(Def::SpecFn(i), ItemKind::SpecFunction, &[f.src.item.span], &mut items);
    }
    for (i, l) in env.lemmas.iter().enumerate() {
        push(Def::Lemma(i), ItemKind::Lemma, &[l.src.item.span], &mut items);
    }
    for (i, t) in env.types.iter().enumerate() {
        let kind = match t.kind {
            TypeSrc::Struct(_) => ItemKind::Struct,
            TypeSrc::Enum(_) => ItemKind::Enum,
            TypeSrc::Alias(a) if a.refinement.is_some() => ItemKind::Refinement,
            TypeSrc::Alias(_) => ItemKind::Alias,
        };
        push(Def::Type(i), kind, &[t.src.item.span], &mut items);
    }
    for (i, c) in env.consts.iter().enumerate() {
        push(Def::Const(i), ItemKind::Constant, &[c.src.item.span], &mut items);
    }

    let mut references = Vec::new();
    for (&(span, def), cx) in &env.observed {
        let enclosing = enclosing_item(loaded, span.file, span);
        let (item_span, site) = match enclosing {
            None => (span, Site::Other),
            Some(item) => (item.span, site_of(item, span, declared.get(&item.span).copied())),
        };
        references.push(Reference { module: env.module_name(cx.module).to_string(), role: cx.role, span, item_span, site, target: index(env, def) });
    }
    let declarations = loaded
        .modules
        .iter()
        .filter(|m| !m.decl_span.is_dummy())
        .map(|m| ModDeclaration { module: m.name.clone(), span: m.decl_span })
        .collect();
    References { items, references, declarations }
}

fn def_name(env: &Env, def: Def) -> String {
    match def {
        Def::Fn(i) => env.fns[i].name.clone(),
        Def::SpecFn(i) => env.spec_fns[i].name.clone(),
        Def::Lemma(i) => env.lemmas[i].name.clone(),
        Def::Type(i) => env.types[i].name.clone(),
        Def::Const(i) => env.consts[i].name.clone(),
    }
}

/// The top-level item of file `file` whose span contains `span`.
fn enclosing_item(loaded: &Loaded, file: FileId, span: Span) -> Option<&ast::Item> {
    let tree = loaded.asts.get(file.0 as usize)?.as_ref()?;
    tree.items.iter().find(|i| contains(i.span, span))
}

fn contains(outer: Span, inner: Span) -> bool {
    outer.file == inner.file && outer.lo <= inner.lo && inner.hi <= outer.hi
}

fn site_of(item: &ast::Item, span: Span, declared: Option<usize>) -> Site {
    let body = match &item.kind {
        ast::ItemKind::Use(_) => return Site::Use,
        ast::ItemKind::Example(_) => return Site::Example,
        ast::ItemKind::Fn(f) => f.body.as_ref().map(|b| b.span),
        ast::ItemKind::Lemma(l) => l.body.as_ref().map(|b| b.span),
        _ => None,
    };
    match declared {
        None => Site::Other,
        Some(i) if body.is_some_and(|b| contains(b, span)) => Site::Body(i),
        Some(i) => Site::Declaration(i),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{check_linked_package, Options};

    fn check(files: &[(&str, &str)], linked: &[&str]) -> (References, Vec<String>) {
        let inputs: Vec<(&str, &[u8])> = files.iter().map(|(p, t)| (*p, t.as_bytes())).collect();
        let linked: Vec<String> = linked.iter().map(|s| s.to_string()).collect();
        let options = Options { package: "p".into(), granted: None };
        let out = check_linked_package(&inputs, &options, &linked).unwrap_or_else(|d| panic!("{:?}", d.into_vec()));
        let paths = out.program.files.clone();
        (out.references, paths)
    }

    /// `module path:offset site -> target` of every reference.
    fn listed(r: &References, paths: &[String]) -> Vec<String> {
        r.references
            .iter()
            .map(|x| {
                let site = match x.site {
                    Site::Use => "use".to_string(),
                    Site::Example => "example".to_string(),
                    Site::Declaration(i) => format!("decl {}", r.items[i].name),
                    Site::Body(i) => format!("body {}", r.items[i].name),
                    Site::Other => "other".to_string(),
                };
                format!("{} {}:{} {site} -> {}", x.module, paths[x.span.file.0 as usize], x.span.lo, r.items[x.target].name)
            })
            .collect()
    }

    fn at(text: &str, needle: &str) -> usize {
        text.find(needle).unwrap_or_else(|| panic!("`{needle}` not in the source"))
    }

    #[test]
    fn each_written_name_is_one_occurrence_with_its_site() {
        let c = "pub struct S { pub v: u8 }\npub const N: usize = 2;\npub fn make() -> S { S { v: 1 } }\n";
        let b = "use c::S;\npub fn get(s: S) -> u8 { let t: c::S = c::make(); t.v + 0 * s.v }\nfn arr(a: [u8; c::N]) -> u8 { a[0] }\n";
        let files = [("src/b.mkt", b), ("src/c.mkt", c), ("src/main.mkt", "fn main() {}\n")];
        let (r, paths) = check(&files, &["b", "c"]);
        let got = listed(&r, &paths);
        let from_b: Vec<&String> = got.iter().filter(|s| s.starts_with("b ")).collect();
        let expected = [
            format!("b src/b.mkt:{} use -> c::S", at(b, "use c::S")),
            format!("b src/b.mkt:{} decl b::get -> c::S", at(b, "S) -> u8")),
            format!("b src/b.mkt:{} body b::get -> c::S", at(b, "c::S =")),
            format!("b src/b.mkt:{} body b::get -> c::make", at(b, "c::make")),
            format!("b src/b.mkt:{} decl b::arr -> c::N", at(b, "c::N")),
        ];
        assert_eq!(from_b, expected.iter().collect::<Vec<_>>());
        // The result type and the struct literal inside `c`, once each.
        assert_eq!(got.iter().filter(|s| s.starts_with("c ")).count(), 2, "{got:?}");
        assert!(r.declarations.is_empty());
    }

    #[test]
    fn contracts_implementations_and_probes_record_an_occurrence_once() {
        let c_spec = "pub enum W { A, B }\npub const K: u8 = 1;\n";
        let b_spec = "use c::W;\npub fn f(x: W) -> u8 ensures result == 1;\nexample f(W::A) == 1;\n";
        // All files of a module share one namespace: the spec file's import serves both.
        let b = "pub fn f(x: W) -> u8 { let y = c::K; if x == W::A { y } else { 1 } }\n";
        let files = [("src/b.mkt", b), ("src/b.spec.mkt", b_spec), ("src/c.mkt", ""), ("src/c.spec.mkt", c_spec), ("src/main.mkt", "mod b;\nfn main() {}\n")];
        let (r, paths) = check(&files, &["c"]);
        let got = listed(&r, &paths);
        let mut unique = got.clone();
        unique.sort();
        unique.dedup();
        assert_eq!(got.len(), unique.len(), "an occurrence is listed once: {got:?}");
        let from_b: Vec<&String> = got.iter().filter(|s| s.starts_with("b ")).collect();
        let expected = [
            format!("b src/b.mkt:{} decl b::f -> c::W", at(b, "W) ->")),
            format!("b src/b.mkt:{} body b::f -> c::K", at(b, "c::K")),
            format!("b src/b.mkt:{} body b::f -> c::W", at(b, "W::A")),
            format!("b src/b.spec.mkt:{} use -> c::W", at(b_spec, "use c::W")),
            format!("b src/b.spec.mkt:{} decl b::f -> c::W", at(b_spec, "W) ->")),
            format!("b src/b.spec.mkt:{} example -> b::f", at(b_spec, "f(W::A)")),
            format!("b src/b.spec.mkt:{} example -> c::W", at(b_spec, "W::A")),
        ];
        assert_eq!(from_b, expected.iter().collect::<Vec<_>>());
        assert_eq!(r.declarations.len(), 1);
        assert_eq!(r.declarations[0].module, "b");
        assert_eq!(paths[r.declarations[0].span.file.0 as usize], "src/main.mkt");
    }
}
