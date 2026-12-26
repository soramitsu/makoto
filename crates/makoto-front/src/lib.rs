//! Makotoc front end: from a package's source files to a validated Makoto Core program
//! (`kotowari/01-language.md`, `kotowari/02-specification.md`, `kotowari/03-core.md`).
//!
//! The entry point is [`check_package`]. It
//!
//! 1. **loads** the package: the root module `src/main.mkt`, the modules its `mod` items
//!    declare, and each module's optional `.spec.mkt` / `.proof.mkt` companions, enforcing the
//!    module rules of ch. 01 §7 and the file-role rules of ch. 02 §10.1 ([`load`]);
//! 2. **resolves** names, imports and visibility (field visibility included), the
//!    sealed-interface reference rule and the acyclic module graph;
//! 3. **evaluates constants** at compile time with every domain and refinement check
//!    (constants raise no proof obligation);
//! 4. **type- and mode-checks** executable, specification, ghost and proof code, and lowers it
//!    to Core in strict evaluation order;
//! 5. runs **Shimenawa**: initialization and moves, call-scoped loans, writability, effects,
//!    totality and unreachable code;
//! 6. **validates** the result with `makoto_validate::validate` (a failure there is an internal
//!    compiler error, reported as such) and computes the facts the driver needs besides Core.
//!
//! The front end is in the trusted computing base: everything it does not fully handle is
//! rejected. The output is deterministic: the same files give byte-identical Core.
//!
//! Diagnostic codes `E0300`–`E0899` are documented in [`codes`].

mod alloc_result;
mod body;
pub mod codes;
#[allow(dead_code)]
mod conc;
mod consts;
mod control;
mod data;
mod derives;
mod drops;
mod heap;
mod intrinsics;
mod env;
mod exec;
mod gate;
mod fn_values;
mod items;
mod load;
mod loans;
mod matching;
mod mono;
mod patterns;
mod proof;
pub mod refs;
mod shimenawa;
mod spec;
mod spec02;
pub mod surface;
mod traits;
mod types;

pub use load::source_map;
pub use mono::rewrite_calls;

/// The trusted declaration bytes this front end uses when it attaches
/// intrinsic contracts. Package tools can check their own embedded copy.
pub const INTRINSIC_CONTRACTS: &[u8] = intrinsics::DECLARATIONS.as_bytes();

use env::{Def, Env};
use makoto_base::{Diagnostic, Diagnostics, SourceMap, Span};
use makoto_core::*;
use makoto_syntax::ast::{ClauseKind, FileRole};
use std::collections::{BTreeMap, BTreeSet};

/// The code and message of a construct of the 0.2 syntax (ch. 01 §8) that this front end
/// does not check: what 0.1 refused it with. Loading refuses every file that has one
/// ([`makoto_syntax::profile::constructs_beyond_0_1`]), so the arms that call this are a
/// second line of defence; no arm accepts such a construct silently.
pub(crate) fn beyond_0_1(u: makoto_syntax::codes::Unsupported) -> (&'static str, String) {
    (u.code(), u.message())
}

/// [`beyond_0_1`] for the expressions and statements of the 0.2 syntax; the ones 0.1 had no
/// refusal code for are unexpected tokens there.
pub(crate) fn node_beyond_0_1(what: Beyond<'_>) -> (&'static str, String) {
    use makoto_syntax::ast::{ExprKind as E, StmtKind as S};
    use makoto_syntax::codes::{Unsupported as U, UNEXPECTED_TOKEN};
    let u = match what {
        Beyond::Expr(E::Tuple(_) | E::TupleField { .. }) => U::Tuples,
        Beyond::Expr(E::MethodCall(_)) => U::Methods,
        Beyond::Expr(E::Closure(_)) => U::Closures,
        Beyond::Expr(E::Subslice { .. }) => U::ElementBorrows,
        Beyond::Expr(E::Try(_)) => return (UNEXPECTED_TOKEN, "not supported in 0.1: the `?` operator".into()),
        Beyond::Expr(E::Deref(_)) => return (UNEXPECTED_TOKEN, "not supported in 0.1: the dereference operator".into()),
        Beyond::Expr(E::View(_)) => return (UNEXPECTED_TOKEN, "not supported in 0.1: views `e@`".into()),
        Beyond::Stmt(S::Loop(_)) => U::LoopLoops,
        Beyond::Stmt(S::For(_)) => U::ForLoops,
        Beyond::Stmt(S::Break(_)) => U::Break,
        Beyond::Stmt(S::Continue(_)) => U::Continue,
        Beyond::Stmt(S::LetPattern(_)) => {
            return (makoto_syntax::codes::BAD_PATTERN, "not supported in 0.1: destructuring `let`".into())
        }
        Beyond::Expr(_) | Beyond::Stmt(_) => return (UNEXPECTED_TOKEN, "not supported in 0.1".into()),
    };
    beyond_0_1(u)
}

/// A node for [`node_beyond_0_1`].
#[derive(Clone, Copy)]
pub(crate) enum Beyond<'a> {
    Expr(&'a makoto_syntax::ast::ExprKind),
    Stmt(&'a makoto_syntax::ast::StmtKind),
}

/// The language profile a package is checked against (ch. 09, ch. 05 §11.1): the manifest's
/// `toolchain.makoto`. `0.1.0` packages keep the 0.1 language exactly, with byte-identical
/// Core (fixture S2-22); `0.2.0` packages may use the services profile (ch. 01 §8).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord)]
pub enum LanguageProfile {
    /// The 0.1 language: everything beyond it is refused at load with the 0.1 codes.
    #[default]
    V0_1,
    /// The 0.2 services profile. The constructs this front end does not check yet are
    /// refused at load, each by name (module `gate`).
    V0_2,
}

/// Options of [`check_package`].
#[derive(Clone, Debug, Default)]
pub struct Options {
    /// The package name from the manifest (`Program.package`).
    pub package: String,
    /// The capabilities granted by the manifest's `[capabilities]` table (missing entries mean
    /// denied). When present, every package-defined function's declared effects are checked
    /// against it (Komainu, ch. 01 §5.2) and a violation is an error. `None` skips the check;
    /// [`check_capabilities`] runs it separately.
    pub granted: Option<BTreeSet<Effect>>,
}

/// The interface facts of one module (ch. 02 §10.1 rule 4).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ModuleInterface {
    /// The module name (`main` for the root).
    pub module: String,
    /// The package-relative path of its spec file, if it has one.
    pub spec_file: Option<String>,
    /// The other modules whose spec items its spec file uses (through `use` or a qualified
    /// path), in module order. Their interface digests feed this module's.
    pub uses: Vec<String>,
}

/// The effects of one package-defined function.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FnEffects {
    pub func: FnId,
    pub name: QName,
    /// The `uses` clause (sorted).
    pub declared: Vec<Effect>,
    /// The effects its calls charge: intrinsic effects and callees' declared effects (sorted;
    /// always a subset of `declared`).
    pub charged: Vec<Effect>,
}

/// Effect facts for Komainu and the Ofuda (ch. 01 §5.2, ch. 05 §6.2 `capabilities`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EffectFacts {
    /// Every package-defined function, in `Program.fns` order. [0.2] A function of a module of
    /// the carried `std` ([`check_linked_package_with_carried_std`]) is listed only when a
    /// function outside those modules reaches it by calls (D-207).
    pub per_fn: Vec<FnEffects>,
    /// The union of the declared effects of every function in `per_fn` (private functions and
    /// tests included): the effects that occur statically.
    pub used: Vec<Effect>,
    /// The union of the declared effects of the functions reachable from the entry point.
    pub reachable: Vec<Effect>,
}

/// One `example` item.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExampleFact {
    /// `module::@example<k>`.
    pub example: QName,
    pub callee: FnId,
    pub callee_name: QName,
    /// `true` for `==` (admitted outcome), `false` for `!=` (forbidden outcome).
    pub positive: bool,
}

/// The result of a successful check.
#[derive(Clone, Debug)]
pub struct FrontOutput {
    /// The lowered program; `makoto_validate::validate` accepts it.
    pub program: Program,
    /// Resolved source facts used by cross-version comparison.
    pub surface: surface::Surface,
    /// The package's source files, numbered as `Program.files` (byte order of the paths).
    pub source_map: SourceMap,
    /// Per module, in module order.
    pub interfaces: Vec<ModuleInterface>,
    /// Public executable functions whose contract is not declared in a spec file (policy
    /// `public_contracts_in_spec_files`), in `Program.fns` order.
    pub public_without_contract: Vec<QName>,
    /// Public, non-test executable declarations before monomorphization. The value
    /// records whether the source contract belongs to a spec file. A reviewer
    /// must also see templates for which this build needs no instance.
    pub public_contracts: BTreeMap<QName, bool>,
    /// Resolved public trait implementations, including logical definitions
    /// outside spec files. An unrepresented dependency prevents review.
    pub trait_review: Result<Option<makoto_base::Digest>, QName>,
    pub effects: EffectFacts,
    /// In `Program.examples` order.
    pub examples: Vec<ExampleFact>,
    /// Every item and source-written reference, for the driver's dependency rules
    /// (observation only; [`refs`]).
    pub references: refs::References,
}

/// Check a package and lower it to Core.
///
/// `files` are the package's files as `(package-relative path with '/' separators, bytes)`;
/// only paths ending in `.mkt` are sources, everything else is ignored. The source map of the
/// diagnostics is [`source_map`]`(files)`, which numbers files exactly as this function does.
/// On failure the diagnostics are sorted by file, position and code.
pub fn check_package(files: &[(&str, &[u8])], options: &Options) -> Result<FrontOutput, Diagnostics> {
    check_linked_package(files, options, &[])
}

/// Check a package with additional module declarations supplied by local library manifests.
/// An explicit declaration in the root retains its original position.
pub fn check_linked_package(files: &[(&str, &[u8])], options: &Options, linked: &[String]) -> Result<FrontOutput, Diagnostics> {
    check_linked_package_as(LanguageProfile::V0_1, files, options, linked)
}

/// [`check_linked_package`] against an explicit language profile. The driver passes the
/// profile of the manifest's `toolchain.makoto` (plan lane L11); [`check_package`] and
/// [`check_linked_package`] check the 0.1 language.
pub fn check_linked_package_as(
    profile: LanguageProfile,
    files: &[(&str, &[u8])],
    options: &Options,
    linked: &[String],
) -> Result<FrontOutput, Diagnostics> {
    check_linked_package_with_std(profile, files, options, linked, &BTreeSet::new())
}

/// Like [`check_linked_package_as`], with the module names of the compiler's own
/// library. The driver establishes their provenance before merging the sources.
/// A package's own files and ordinary linked dependencies cannot introduce
/// `std::module::item` spellings.
pub fn check_linked_package_with_std(
    profile: LanguageProfile,
    files: &[(&str, &[u8])],
    options: &Options,
    linked: &[String],
    std_modules: &BTreeSet<String>,
) -> Result<FrontOutput, Diagnostics> {
    check_linked_package_with_origins(profile, files, options, linked, std_modules, &BTreeSet::new())
}

/// Like [`check_linked_package_with_std`], retaining the operation namespace of
/// independently checked 0.1 dependencies in a 0.2 program. The driver supplies
/// `legacy_modules` from the owning library manifests. The complete program is
/// still elaborated, validated and proved under the root profile.
pub fn check_linked_package_with_origins(
    profile: LanguageProfile,
    files: &[(&str, &[u8])],
    options: &Options,
    linked: &[String],
    std_modules: &BTreeSet<String>,
    legacy_modules: &BTreeSet<String>,
) -> Result<FrontOutput, Diagnostics> {
    check_linked_package_with_carried_std(profile, files, options, linked, std_modules, legacy_modules, &BTreeSet::new())
}

/// [0.2] Like [`check_linked_package_with_origins`], naming the modules of the toolchain `std`
/// that the driver links as a dependency (`carried`, ch. 05 §11.4). The driver selects one
/// set of `std` modules for the whole source graph, so a package can link modules that only a
/// sibling dependency imports. A function of a carried module is charged to the package (the
/// [`EffectFacts`] `per_fn` and `used` sets, and so Komainu's `E0701`) only when a function
/// outside the carried modules reaches it by calls (D-207). Every function is still elaborated,
/// validated and proved. The driver passes an empty set when it checks `std` itself, whose
/// modules are then the package's own; with an empty set this is
/// [`check_linked_package_with_origins`].
pub fn check_linked_package_with_carried_std(
    profile: LanguageProfile,
    files: &[(&str, &[u8])],
    options: &Options,
    linked: &[String],
    std_modules: &BTreeSet<String>,
    legacy_modules: &BTreeSet<String>,
    carried: &BTreeSet<String>,
) -> Result<FrontOutput, Diagnostics> {
    let mut diags = Diagnostics::new();
    let loaded = match load::load(files, linked, profile, &mut diags) {
        Some(l) if !diags.has_errors() => l,
        _ => return Err(sorted(diags)),
    };
    let mut env = Env::with_origins(&loaded, profile, std_modules, legacy_modules);
    let parts = elaborate(&mut env);
    diags.extend(std::mem::take(&mut env.diags));
    let Some(parts) = parts.filter(|_| !diags.has_errors()) else { return Err(failure(diags)) };
    let output = assemble(&mut env, &loaded, parts, options, carried);
    match output {
        Ok(out) => Ok(out),
        Err(d) => {
            diags.extend(d);
            diags.extend(std::mem::take(&mut env.diags));
            Err(failure(diags))
        }
    }
}

/// The diagnostics of a rejected package, sorted. A rejection always carries an error: if an
/// item failed without one (a front-end defect), an internal error says so.
fn failure(mut diags: Diagnostics) -> Diagnostics {
    if !diags.has_errors() {
        diags.push(Diagnostic::error(
            codes::INTERNAL,
            Span::DUMMY,
            "internal compiler error: an item could not be checked, but no error was reported for it",
        ));
    }
    sorted(diags)
}

/// Komainu: every package-defined function's declared effects must lie within the granted
/// capabilities (ch. 01 §5.2). Returns one error per function that exceeds the grant.
pub fn check_capabilities(output: &FrontOutput, granted: &BTreeSet<Effect>) -> Diagnostics {
    let mut d = Diagnostics::new();
    for f in &output.effects.per_fn {
        for e in &f.declared {
            if !granted.contains(e) {
                let span = output.program.func(f.func).span;
                d.push(Diagnostic::error(
                    codes::CAPABILITY_DENIED,
                    span,
                    format!("`{}` uses `{}`, which the package's `[capabilities]` do not grant", f.name, e.name()),
                ));
            }
        }
    }
    d
}

fn sorted(d: Diagnostics) -> Diagnostics {
    let mut v = d.into_vec();
    v.sort_by(|a, b| (a.span.file, a.span.lo, &a.code).cmp(&(b.span.file, b.span.lo, &b.code)));
    let mut out = Diagnostics::new();
    for x in v {
        out.push(x);
    }
    out
}

struct Parts {
    spec_fns: Vec<SpecFn>,
    lemmas: Vec<Lemma>,
    fns: Vec<Func>,
    charged: Vec<BTreeSet<Effect>>,
    examples: Vec<Example>,
    entry: FnId,
}

/// Resolve, check and lower every item. `None` if anything failed (the diagnostics are in
/// `env.diags`).
fn elaborate(env: &mut Env) -> Option<Parts> {
    // Definitions: types, refinement predicates, constants, signatures.
    for t in 0..env.types.len() {
        let _ = env.force_type(t, Span::DUMMY);
    }
    env.check_struct_recursion();
    env.check_derive_copy();
    let mut ok = true;
    for t in 0..env.types.len() {
        if matches!(env.types[t].kind, env::TypeSrc::Alias(a) if a.refinement.is_some())
            || matches!(env.types[t].kind, env::TypeSrc::Invariant { .. })
        {
            ok &= env.force_pred(t).is_ok();
        }
    }
    ok &= env.check_const_functions().is_ok();
    for c in 0..env.consts.len() {
        let _ = env.force_const(c, Span::DUMMY);
    }
    for f in 0..env.fns.len() {
        let _ = env.force_fn_sig(f);
    }
    fn_values::check_signatures(env);
    for f in 0..env.spec_fns.len() {
        if !env.spec_template(f) {
            let _ = env.force_spec_sig(f);
        }
    }
    for l in 0..env.lemmas.len() {
        if !env.lemma_template(l) {
            let _ = env.force_lemma_sig(l);
        }
    }

    // Contracts and proof steps can request more concrete logical bodies.
    // Each table grows only at the tail. Lower each specialization exactly once,
    // preserving existing source order and the direct IDs of non-generic programs.
    let mut spec_fns = Vec::new();
    let mut lemmas = Vec::new();
    let (mut next_spec, mut next_lemma) = (0, 0);
    let mut lower_logic = |env: &mut Env| {
        let mut passed = true;
        while next_spec < env.spec_fns.len() || next_lemma < env.lemmas.len() {
            while next_spec < env.spec_fns.len() {
                let i = next_spec;
                next_spec += 1;
                if env.spec_template(i) {
                    continue;
                }
                match items::lower_spec_fn(env, i) {
                    Ok(f) => spec_fns.push(f),
                    Err(()) => passed = false,
                }
            }
            while next_lemma < env.lemmas.len() {
                let i = next_lemma;
                next_lemma += 1;
                if env.lemma_template(i) {
                    continue;
                }
                match items::lower_lemma(env, i) {
                    Ok(l) => lemmas.push(l),
                    Err(()) => passed = false,
                }
            }
        }
        passed
    };
    ok &= lower_logic(env);
    let mut fns = Vec::new();
    let mut charged = Vec::new();
    // The tail grows while lowering calls in concrete bodies and in examples.
    let mut next = 0;
    let mut lower_pending = |env: &mut Env| {
        let mut passed = true;
        while next < env.fns.len() {
            let i = next;
            next += 1;
            if env.fns[i].template() {
                continue;
            }
            match items::lower_fn(env, i) {
                Ok((f, facts)) => {
                    let d = shimenawa::check_init(&f);
                    if !d.is_empty() {
                        passed = false;
                        env.diags.extend(d);
                    }
                    env.mono.order.push(i);
                    fns.push(f);
                    charged.push(facts.charged);
                }
                Err(()) => passed = false,
            }
        }
        passed
    };
    ok &= lower_pending(env);
    let mut examples = Vec::new();
    for i in 0..env.examples.len() {
        match items::lower_example(env, i) {
            Ok(e) => examples.push(e),
            Err(()) => ok = false,
        }
    }
    ok &= lower_pending(env);
    ok &= lower_logic(env);
    let entry = check_main_and_tests(env);
    if !ok || env.diags.has_errors() {
        return None;
    }
    if !env.mono.enabled {
        check_call_graphs(env, &fns, &spec_fns, &lemmas);
    }
    check_module_graph(env);
    if env.diags.has_errors() {
        return None;
    }
    Some(Parts { spec_fns, lemmas, fns, charged, examples, entry: entry? })
}

/// `main` in the root module (ch. 01 §6.5) and the shape of `#[test]` functions (ch. 01 §7).
fn check_main_and_tests(env: &mut Env) -> Option<FnId> {
    for i in 0..env.fns.len() {
        let Ok(sig) = env.force_fn_sig(i) else { continue };
        if !sig.test {
            continue;
        }
        let (src, f) = env.fns[i].head();
        let has_requires = f.clauses.iter().any(|c| matches!(c.kind, ClauseKind::Requires(_)));
        if !sig.params.is_empty() || sig.ret != Ty::Unit || has_requires {
            env.err(
                codes::BAD_TEST,
                src.item.span,
                "a `#[test]` function takes no parameters, returns `()` and has no `requires`",
            );
        }
    }
    let main = match env.ns[0].get("main") {
        Some(e) if !e.imported => e.def,
        _ => {
            let span = env.loaded.modules[0].files[1].map(|f| Span::new(f, 0, 0)).unwrap_or(Span::DUMMY);
            env.err(codes::BAD_MAIN, span, "the root module must define `fn main()` (0.1 builds binary packages)");
            return None;
        }
    };
    let Def::Fn(idx) = main else {
        let span = env.ns[0]["main"].span;
        env.err(codes::BAD_MAIN, span, "`main` in the root module must be a function");
        return None;
    };
    let sig = env.force_fn_sig(idx).ok()?;
    let (src, f) = env.fns[idx].head();
    let has_requires = f.clauses.iter().any(|c| matches!(c.kind, ClauseKind::Requires(_)));
    let ret_ok = sig.ret == Ty::Unit || sig.ret == Ty::Int(IntTy::U8);
    if !sig.params.is_empty() || has_requires || !ret_ok || sig.test {
        env.err(
            codes::BAD_MAIN,
            src.item.span,
            "`main` takes no parameters, has no `requires`, returns `()` or `u8`, and is not a test (ch. 01 §6.5)",
        );
        return None;
    }
    Some(Env::fn_id(idx))
}

fn check_call_graphs(env: &mut Env, fns: &[Func], spec_fns: &[SpecFn], lemmas: &[Lemma]) {
    let first = env::FIRST_USER_FN as usize;
    // Functions.
    let edges: Vec<BTreeSet<usize>> = fns
        .iter()
        .map(|f| shimenawa::fn_callees(f).into_iter().filter(|g| (first..first + fns.len()).contains(g)).map(|g| g - first).collect())
        .collect();
    for (i, f) in fns.iter().enumerate() {
        let recursive = edges[i].contains(&i);
        if recursive && f.inline_always {
            env.err(codes::RECURSIVE_INLINE, f.span, format!("`#[inline(always)]` requires a nonrecursive function, but `{}` calls itself", f.name));
        }
        if !f.partial && edges[i].iter().any(|&j| fns[j].partial) {
            shimenawa::visit_calls(f, &mut |id, _, span| {
                if let Some(g) = id.index().checked_sub(first).and_then(|j| fns.get(j)).filter(|g| g.partial) {
                    env.err(codes::PARTIAL_CALL_IN_TOTAL, span, format!("total function `{}` calls partial function `{}`", f.name, g.name));
                }
            });
        }
        if recursive && !f.partial && f.decreases.is_empty() {
            env.err(codes::RECURSION_WITHOUT_DECREASES, f.span, format!("`{}` calls itself and needs a `decreases` measure", f.name));
        }
        if !recursive && !f.decreases.is_empty() {
            env.err(codes::DECREASES_WITHOUT_RECURSION, f.span, format!("`decreases` on `{}`, which does not call itself", f.name));
        }
    }
    let names: Vec<(String, Span)> = fns.iter().map(|f| (f.name.to_string(), f.span)).collect();
    for comp in shimenawa::cycles(&edges) {
        if let Some(&dispatch) = comp.iter().find(|&&i| fn_values::dispatch(&fns[i].name.name)) {
            for &i in &comp {
                shimenawa::visit_calls(&fns[i], &mut |id, _, span| {
                    if id.index() == first + dispatch {
                        env.err(codes::FN_VALUE_CYCLE, span, "a call through a function value forms a recursive cycle");
                    }
                });
            }
        } else {
            report_cycle(env, &comp, &names, "function");
        }
    }
    // Lemmas.
    let edges: Vec<BTreeSet<usize>> = lemmas.iter().map(|l| l.body.as_deref().map(shimenawa::lemma_callees).unwrap_or_default()).collect();
    let names: Vec<(String, Span)> = lemmas.iter().map(|l| (l.name.to_string(), l.span)).collect();
    report_cycles(env, &edges, &names, "lemma");
    // Spec functions, through their requires, measures and bodies.
    let edges: Vec<BTreeSet<usize>> = spec_fns
        .iter()
        .map(|f| {
            let mut out = BTreeSet::new();
            for c in &f.requires {
                shimenawa::spec_callees(&c.prop, &mut out);
            }
            for m in &f.decreases {
                shimenawa::spec_callees(m, &mut out);
            }
            shimenawa::spec_callees(&f.body, &mut out);
            out
        })
        .collect();
    let names: Vec<(String, Span)> = spec_fns.iter().map(|f| (f.name.to_string(), f.span)).collect();
    report_cycles(env, &edges, &names, "spec function");
}

fn report_cycles(env: &mut Env, edges: &[BTreeSet<usize>], names: &[(String, Span)], kind: &str) {
    for comp in shimenawa::cycles(edges) {
        report_cycle(env, &comp, names, kind);
    }
}

/// The explicit call graph has already passed. A parameter, result or intermediate
/// type can introduce a further call via its invariant, including after specialization.
/// Those edges have no recursive call site at which to prove a decrease.
fn check_refinement_dependencies(env: &mut Env, program: &Program) {
    // A constructor in the predicate can require another predicate even when
    // neither one contains a function call. Reads of a child need no coercion.
    let predicates = makoto_validate::predicate_cycles::predicate_dependencies(program);
    for (i, deps) in predicates.iter().enumerate() {
        if deps.contains(&i) {
            if let TypeDef::Refine(r) = &program.types[i] {
                env.err(codes::TYPE_CYCLE, r.pred.span, format!("the refinement predicate of `{}` depends on itself", r.name));
            }
        }
    }
    if predicates.iter().any(|deps| !deps.is_empty()) {
        for cycle in shimenawa::cycles(&predicates) {
            let names: Vec<_> = cycle.iter().map(|&i| program.types[i].name().to_string()).collect();
            if let TypeDef::Refine(r) = &program.types[cycle[0]] {
                env.err(codes::TYPE_CYCLE, r.pred.span, format!("cyclic refinement predicates for {}", names.join(", ")));
            }
        }
    }
    let edges = makoto_validate::dependencies::spec_dependencies(program);
    for (i, deps) in edges.iter().enumerate() {
        if deps.contains(&i) {
            let f = &program.spec_fns[i];
            env.err(codes::BAD_SPEC_RECURSION, f.span, format!("spec function `{}` depends on itself through a refinement predicate", f.name));
        }
    }
    for cycle in shimenawa::cycles(&edges) {
        let names: Vec<_> = cycle.iter().map(|&i| program.spec_fns[i].name.to_string()).collect();
        env.err(
            codes::BAD_SPEC_RECURSION,
            program.spec_fns[cycle[0]].span,
            format!("a refinement predicate creates a dependency cycle between spec functions {}", names.join(", ")),
        );
    }
}

fn report_cycle(env: &mut Env, comp: &[usize], names: &[(String, Span)], kind: &str) {
    let list: Vec<&str> = comp.iter().map(|i| names[*i].0.as_str()).collect();
    env.err(
        codes::UNSUPPORTED_MUTUAL_RECURSION,
        names[comp[0]].1,
        format!("not supported in 0.1: mutual recursion ({kind} call cycle through {})", list.join(", ")),
    );
}

fn check_module_graph(env: &mut Env) {
    let n = env.loaded.modules.len();
    let mut edges = vec![BTreeSet::new(); n];
    for (a, b) in env.mod_edges.keys() {
        edges[*a].insert(*b);
    }
    for comp in shimenawa::cycles(&edges) {
        let list: Vec<String> = comp.iter().map(|m| env.module_name(*m).to_string()).collect();
        let span = comp
            .iter()
            .find_map(|a| comp.iter().find_map(|b| env.mod_edges.get(&(*a, *b)).copied()))
            .unwrap_or(Span::DUMMY);
        env.err(codes::MODULE_CYCLE, span, format!("the module dependency graph has a cycle through {}", list.join(", ")));
    }
}

/// [0.2] Name the synthetic types and the inherent methods by canonical text (ch. 03 §6.1):
/// a tuple `(A,B)` and a `Result` instance `Result<T,E>` in the prelude module, a method
/// `Type::method` in the module of its `impl` block. Synthetic types are named in order of
/// creation, so an element's name exists before the type that contains it.
fn name_synthetic_items(env: &mut Env, program: &mut Program) {
    use makoto_core::names::{canonical_type, inherent_method_name, instance_name};
    let base = env.core_types.len();
    env.name_record_instances(program, |env, program, k| {
        let name = match &env.synth[k] {
            env::SynthType::AllocError => "AllocError".into(),
            env::SynthType::Tuple(_) => canonical_type(program, &Ty::Struct(TypeId((base + k) as u32))),
            env::SynthType::Result(ok, err) => instance_name("Result", &[canonical_type(program, ok), canonical_type(program, err)]),
        };
        match &mut program.types[base + k] {
            TypeDef::Struct(s) => s.name.name = name,
            TypeDef::Enum(e) => e.name.name = name,
            TypeDef::Refine(_) => unreachable!("synthetic types are structs and enums"),
        }
    });
    for &i in env.views.values() {
        let method = &env.spec_fns[i];
        program.spec_fns[env.spec_id(i).index()].name.name = env.member_name(method.src.imp, &method.name);
    }
    for (&i, m) in &env.traits.specs {
        program.spec_fns[env.spec_id(i).index()].name.name = env.member_name(m.cx.imp, &env.spec_fns[i].name);
    }
    for (&i, m) in &env.traits.laws {
        program.lemmas[env.lemma_id(i).index()].name.name = env.member_name(m.cx.imp, &env.lemmas[i].name);
    }
    for (&fi, &ii) in &env.method_of {
        let Some(self_ty) = env.impls[ii].self_ty.done() else { continue };
        let text = canonical_type(program, self_ty);
        let pos = env.mono.order.binary_search(&fi).expect("concrete method");
        let f = &mut program.fns[Env::fn_id(pos).index()];
        f.name.name = if env.traits.methods.contains_key(&fi) {
            env.member_name(Some(ii), &env.fns[fi].name)
        } else {
            inherent_method_name(&text, &env.fns[fi].name)
        };
    }
}

/// [0.2] Test support: check a package under the 0.2 profile and return its Core program
/// before validation (the 0.1 validator refuses every 0.2 node until plan lane L5 extends it).
#[cfg(test)]
pub(crate) fn lower_02(files: &[(&str, &str)]) -> Result<Program, Diagnostics> {
    let inputs: Vec<(&str, &[u8])> = files.iter().map(|(p, t)| (*p, t.as_bytes())).collect();
    let options = Options { package: "probe".into(), ..Options::default() };
    let mut diags = Diagnostics::new();
    let loaded = match load::load(&inputs, &[], LanguageProfile::V0_2, &mut diags) {
        Some(l) if !diags.has_errors() => l,
        _ => return Err(sorted(diags)),
    };
    let mut env = Env::new(&loaded, LanguageProfile::V0_2);
    let parts = elaborate(&mut env);
    diags.extend(std::mem::take(&mut env.diags));
    let Some(parts) = parts.filter(|_| !diags.has_errors()) else { return Err(failure(diags)) };
    assemble_program(&mut env, &loaded, parts, &options).map(|(p, _)| p)
}

fn assemble(
    env: &mut Env,
    loaded: &load::Loaded,
    parts: Parts,
    options: &Options,
    carried: &BTreeSet<String>,
) -> Result<FrontOutput, Diagnostics> {
    let (program, parts) = assemble_program(env, loaded, parts, options)?;
    finish(env, loaded, program, parts, options, carried)
}

/// What `finish` needs of the elaborated parts after the program is built.
struct Rest {
    charged: Vec<BTreeSet<Effect>>,
    entry: FnId,
}

/// Build the Core program: types (source-defined, then synthetic), constants (source, then
/// lent literals), functions, examples; then name the synthetic items.
fn assemble_program(env: &mut Env, loaded: &load::Loaded, parts: Parts, options: &Options) -> Result<(Program, Rest), Diagnostics> {
    // Types.
    let mut types = Vec::new();
    for k in 0..env.core_types.len() {
        let idx = env.core_types[k];
        let rec_src = env.types[idx].src;
        let name = QName::new(env.module_name(rec_src.module), env.types[idx].name.clone());
        let span = rec_src.item.span;
        let id = TypeId(k as u32);
        let def = match env.types[idx].kind {
            env::TypeSrc::Struct(s) => {
                let origin = s.generics.as_ref().map(|_| TypeOrigin::Instance);
                let fields = env.struct_fields(id).into_iter().map(|f| FieldDef { name: f.name, ty: f.ty }).collect();
                let linear = rec_src.item.attrs.iter().any(|a| a.name.name == "linear");
                TypeDef::Struct(StructDef { name, fields, copy: env.struct_is_copy(id), linear, origin, span })
            }
            env::TypeSrc::Enum(_) => {
                let origin = name.name.starts_with("{fn#").then_some(TypeOrigin::FnType);
                TypeDef::Enum(EnumDef { name, variants: env.enum_variants(id), payloads: env.enum_payloads(id), origin, span })
            }
            env::TypeSrc::Alias(_) | env::TypeSrc::Invariant { .. } => {
                let base = env.refine_base(id).expect("checked refinement base");
                let pred = env.types[idx].pred.done().expect("checked refinement predicate").clone();
                TypeDef::Refine(RefineDef { name, base, pred, span })
            }
        };
        types.push(def);
    }
    // [0.2] Synthetic types, after the source-defined ones in order of first demand. Their
    // names are canonical texts, set below once the program exists.
    for k in 0..env.synth.len() {
        let id = TypeId((env.core_types.len() + k) as u32);
        let def = match env.synth[k].clone() {
            env::SynthType::AllocError => TypeDef::Struct(StructDef {
                name: QName::new(env::PRELUDE_MODULE, "AllocError"),
                fields: Vec::new(),
                copy: true,
                linear: false,
                origin: None,
                span: Span::DUMMY,
            }),
            env::SynthType::Tuple(ts) => TypeDef::Struct(StructDef {
                name: QName::new(env::PRELUDE_MODULE, ""),
                fields: ts.into_iter().enumerate().map(|(i, ty)| FieldDef { name: i.to_string(), ty }).collect(),
                copy: env.struct_is_copy(id),
                linear: false,
                origin: Some(TypeOrigin::Tuple),
                span: Span::DUMMY,
            }),
            env::SynthType::Result(ok, err) => TypeDef::Enum(EnumDef {
                name: QName::new(env::PRELUDE_MODULE, ""),
                variants: vec!["Ok".into(), "Err".into()],
                payloads: vec![vec![ok], vec![err]],
                origin: Some(TypeOrigin::Instance),
                span: Span::DUMMY,
            }),
        };
        types.push(def);
    }
    // Constants: the evaluated value as a literal tree.
    let mut consts = Vec::new();
    for i in 0..env.consts.len() {
        let (ty, v) = env.force_const(i, Span::DUMMY).map_err(|()| Diagnostics::new())?;
        let src = env.consts[i].src;
        let vspan = env.consts[i].c.value.span;
        let value = env.literal_tree(&v, &ty, vspan);
        consts.push(ConstDef {
            name: QName::new(env.module_name(src.module), env.consts[i].name.clone()),
            ty,
            value,
            public: src.item.vis.is_pub(),
            span: src.item.span,
        });
    }
    // [0.2] String literals lent as constants, after the source constants (ch. 03 §6.2).
    for (k, bytes) in env.lit_consts.iter().enumerate() {
        let u8t = Ty::Int(IntTy::U8);
        let ty = Ty::Array(Box::new(u8t.clone()), bytes.len() as u32);
        let elems = bytes.iter().map(|b| Spec::new(SpecKind::Int(b.to_string()), u8t.clone(), Span::DUMMY)).collect();
        consts.push(ConstDef {
            name: QName::new(env.module_name(0), format!("{{str#{k}}}")),
            ty: ty.clone(),
            value: Spec::new(SpecKind::Array(elems), ty, Span::DUMMY),
            public: false,
            span: Span::DUMMY,
        });
    }
    let mut fns: Vec<Func> = makoto_validate::build::INTRINSICS.iter().map(|i| makoto_validate::build::intrinsic_func(*i)).collect();
    fns.extend(parts.fns);
    let mut program = Program {
        package: options.package.clone(),
        files: loaded.paths.clone(),
        types,
        consts,
        spec_fns: parts.spec_fns,
        lemmas: parts.lemmas,
        fns,
        examples: parts.examples,
        entry: Some(parts.entry),
    };
    name_synthetic_items(env, &mut program);
    let mut charged = parts.charged;
    if env.mono.enabled {
        mono::finalize(env, &mut program, &mut charged);
        check_call_graphs(env, &program.fns[env::FIRST_USER_FN as usize..], &program.spec_fns, &program.lemmas);
        if env.diags.has_errors() {
            return Err(sorted(std::mem::take(&mut env.diags)));
        }
    }
    intrinsics::append(env, &mut program)?;
    if env.v02() {
        if program.types.iter().any(|t| matches!(t, TypeDef::Refine(_))) {
            check_refinement_dependencies(env, &program);
            if env.diags.has_errors() {
                return Err(sorted(std::mem::take(&mut env.diags)));
            }
        }
        if env.types.iter().any(|t| matches!(t.kind, env::TypeSrc::Invariant { .. })) {
            loans::check_component_contracts(&program)?;
        }
        drops::elaborate(&mut program, env)?;
    }
    let entry = program.entry.expect("root entry");
    Ok((program, Rest { charged, entry }))
}

/// The source error for a use the validator refuses because an earlier check of the place may
/// no longer hold. The front end checks a place where the source names it and the program
/// decides what runs before the use, so this refusal is about the source. A place that was
/// never checked, or any other refusal, is a defect of the front end.
fn lapsed_check(d: &Diagnostic) -> Option<Diagnostic> {
    use makoto_validate::validate::{E_BOUNDS, E_RANGE_PROVENANCE, E_VARIANT_PROVENANCE};
    let rest = match d.code.as_str() {
        E_BOUNDS | E_RANGE_PROVENANCE => d.message.split_once(": the length of `").filter(|(_, r)| r.contains("` may have changed since "))?.1,
        E_VARIANT_PROVENANCE => d.message.split_once(": no `VariantCheck` of `").filter(|(_, r)| r.ends_with("(or the place was written since)"))?.1,
        _ => return None,
    };
    // `name#3.field[%t4#9]`: the source knows the name of the root.
    let root = rest.split(['#', '.', '[', '`']).next().filter(|r| !r.is_empty() && !r.starts_with('%'));
    let what = root.map_or("this place".to_string(), |r| format!("the part of `{r}` used here"));
    Some(
        Diagnostic::error(codes::CHECK_LAPSED, d.span, format!("{what} may have been replaced or removed after it was checked and before this use (ch. 01 §6.2)"))
            .with_note("compute the new value into a local first, or index or match again after the change"),
    )
}

/// Validate the program and collect the facts for the driver.
fn finish(
    env: &mut Env,
    loaded: &load::Loaded,
    program: Program,
    parts: Rest,
    options: &Options,
    carried: &BTreeSet<String>,
) -> Result<FrontOutput, Diagnostics> {
    let validate = if env.v02() { makoto_validate::validate_02 } else { makoto_validate::validate };
    if let Err(ds) = validate(&program) {
        let mut out = Diagnostics::new();
        let ds: Vec<Diagnostic> = ds.into_iter().collect();
        if let Some(lapsed) = ds.iter().map(lapsed_check).collect::<Option<Vec<_>>>() {
            let mut seen = BTreeSet::new();
            for d in lapsed {
                if seen.insert((d.span, d.message.clone())) {
                    out.push(d);
                }
            }
            return Err(out);
        }
        for d in ds {
            out.push(Diagnostic::error(
                codes::INTERNAL,
                d.span,
                format!("internal compiler error: the front end produced ill-formed Core ({}): {}", d.code, d.message),
            ));
        }
        return Err(out);
    }

    // This trace property needs the bodies of the linked callees. Check it
    // on validated Core, independently of the pure value postconditions.
    let mut errors = Diagnostics::new();
    for (position, &record) in env.mono.order.iter().enumerate() {
        let Some(attr) = env.fns[record].alloc_error_contract() else { continue };
        let id = Env::fn_id(position);
        let f = program.func(id);
        let valid_result = matches!(env.result_parts(&f.ret), Some((_, Ty::Struct(t)))
            if matches!(env.synth_of(t), Some(env::SynthType::AllocError)));
        if !valid_result {
            errors.push(Diagnostic::error(codes::UNJUSTIFIED_ALLOC_ERROR, attr,
                "`#[err_only_on_alloc_failure]` requires a `Result<T, AllocError>` return type"));
        } else if !alloc_result::always_ok_when_allocations_succeed(&program, id) {
            errors.push(Diagnostic::error(codes::UNJUSTIFIED_ALLOC_ERROR, attr,
                format!("cannot establish that `{}` returns `Ok` when all reservations succeed", f.name)));
        }
    }
    if !errors.is_empty() {
        return Err(sorted(errors));
    }

    // Facts for the driver.
    let first = env::FIRST_USER_FN as usize;
    // [0.2] A function of the carried `std` is charged only when a function outside it
    // reaches it by calls (D-207). Calls through closures and function values are direct
    // calls in Core (D-165), so the call graph is complete.
    let is_carried = |k: usize| carried.contains(&program.fns[k].name.module);
    let mut reached = BTreeSet::new();
    let mut pending: Vec<usize> = (first..first + parts.charged.len()).filter(|&k| !is_carried(k)).collect();
    while let Some(i) = pending.pop() {
        if reached.insert(i) {
            pending.extend(shimenawa::fn_callees(&program.fns[i]));
        }
    }
    let mut per_fn = Vec::new();
    let mut used = BTreeSet::new();
    for (k, f) in program.fns.iter().enumerate().skip(first).take(parts.charged.len()) {
        if is_carried(k) && !reached.contains(&k) {
            continue;
        }
        used.extend(f.effects.iter().copied());
        per_fn.push(FnEffects {
            func: FnId(k as u32),
            name: f.name.clone(),
            declared: f.effects.clone(),
            charged: parts.charged[k - first].iter().copied().collect(),
        });
    }
    let mut reachable = BTreeSet::new();
    let mut seen = BTreeSet::new();
    let mut stack = vec![parts.entry.index()];
    while let Some(i) = stack.pop() {
        if !seen.insert(i) {
            continue;
        }
        let f = &program.fns[i];
        reachable.extend(f.effects.iter().copied());
        stack.extend(shimenawa::fn_callees(f));
    }
    let effects = EffectFacts { per_fn, used: used.into_iter().collect(), reachable: reachable.into_iter().collect() };
    let interfaces = loaded
        .modules
        .iter()
        .enumerate()
        .map(|(m, ms)| ModuleInterface {
            module: ms.name.clone(),
            spec_file: ms.files[load::role_slot(FileRole::Spec)].map(|f| loaded.paths[f.0 as usize].clone()),
            uses: env.spec_deps[m].iter().map(|d| env.module_name(*d).to_string()).collect(),
        })
        .collect();
    let declared_methods = surface::review::declared_methods(env, &program);
    let declared = |i: usize| env.fns[i].decl.is_some() || declared_methods.contains(&i);
    let public_contracts = env.fns.iter().take(env.mono.source_count).enumerate()
        .filter(|(i, f)| env.def_public(env::Def::Fn(*i)) && !f.sig.done().is_some_and(|s| s.test))
        .map(|(i, f)| (QName::new(env.module_name(f.module), env.member_name(f.head().0.imp, &f.name)), declared(i)))
        .collect();
    let public_without_contract = env
        .mono.order
        .iter()
        .filter(|&&i| !declared(i))
        .map(|&i| &env.fns[i])
        .filter(|f| f.sig.done().is_some_and(|sig| sig.public && !sig.test))
        .map(|f| QName::new(env.module_name(f.module), env.member_name(f.head().0.imp, &f.name)))
        .collect();
    let examples = program
        .examples
        .iter()
        .map(|e| ExampleFact { example: e.name.clone(), callee: e.callee, callee_name: program.func(e.callee).name.clone(), positive: e.positive })
        .collect();
    let references = refs::collect(env, loaded);
    let surface = surface::Surface::collect(env, &program, &references);
    let trait_review = surface::review::digest_impls(env, &program, &surface);
    let out = FrontOutput { program, surface, source_map: loaded.source_map.clone(), interfaces, public_without_contract, public_contracts, trait_review, effects, examples, references };
    if let Some(granted) = &options.granted {
        let d = check_capabilities(&out, granted);
        if !d.is_empty() {
            return Err(d);
        }
    }
    let _: BTreeMap<(), ()> = BTreeMap::new();
    Ok(out)
}

#[cfg(test)]
mod language_tests;
#[cfg(test)]
mod tests_02;
#[cfg(test)]
mod invariant_tests;
