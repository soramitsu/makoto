//! Package loading (ch. 01 §7, ch. 02 §10.1): from the package's source files, given as
//! `(package-relative path, bytes)` pairs, to the parsed files of the root module and every
//! declared module, in module order.
//!
//! The loader never reads the file system: what is checked is exactly what the driver hashed.
//!
//! Rules implemented here:
//! * only paths ending in `.mkt` are sources; every other path (the manifest, proof scripts) is
//!   ignored. A source must lie directly in `src/` (nested modules are not in 0.1);
//! * files are numbered by the byte order of their paths (ch. 03 §5); that numbering is the
//!   [`FileId`] of every span and the order of `Program.files`;
//! * the root module is `src/main.mkt` (binary packages only; `src/lib.mkt` is a library
//!   package and not supported in 0.1); `mod name;` items of the root module's implementation
//!   file declare the other modules, each backed by `src/name.mkt` and optionally
//!   `src/name.spec.mkt` / `src/name.proof.mkt`; the root module may have `main.spec.mkt` and
//!   `main.proof.mkt`;
//! * `mod` anywhere else, a duplicate `mod`, `mod main;`, a missing module file and a source
//!   file that belongs to no declared module are errors;
//! * a file that parses but uses syntax beyond 0.1 (ch. 01 §8) is refused, construct by
//!   construct, by [`makoto_syntax::profile::constructs_beyond_0_1`]; like a parse error, that
//!   stops the package before resolution.

use crate::codes;
use makoto_base::{Diagnostic, Diagnostics, FileId, SourceMap, Span};
use makoto_syntax::ast::{self, FileRole, ItemKind};
use std::collections::BTreeMap;

/// Index of a module in [`Loaded::modules`]: the root module is 0, the declared modules
/// follow in the order of their `mod` items.
pub(crate) type ModId = usize;

/// The role slots of a module's files, in the companion order of ch. 03 §5 (spec, impl,
/// proof).
pub(crate) const ROLE_ORDER: [FileRole; 3] = [FileRole::Spec, FileRole::Impl, FileRole::Proof];

pub(crate) fn role_slot(role: FileRole) -> usize {
    match role {
        FileRole::Spec => 0,
        FileRole::Impl => 1,
        FileRole::Proof => 2,
    }
}

pub(crate) struct ModuleSrc {
    pub name: String,
    /// By [`role_slot`].
    pub files: [Option<FileId>; 3],
    /// The `mod` item (the root module has `Span::DUMMY`).
    pub decl_span: Span,
}

pub(crate) struct Loaded {
    pub source_map: SourceMap,
    /// Package-relative paths of the source files, indexed by `FileId` (byte order).
    pub paths: Vec<String>,
    /// The parsed files, indexed by `FileId`; `None` for a file that is not valid UTF-8.
    pub asts: Vec<Option<ast::File>>,
    pub modules: Vec<ModuleSrc>,
    pub coercions: Vec<crate::fn_values::Coercion>,
}

struct Candidate<'a> {
    path: String,
    bytes: &'a [u8],
}

/// The source files among the inputs, sorted by path bytes, with the diagnostics about
/// misplaced or duplicate paths.
fn candidates<'a>(files: &[(&str, &'a [u8])], diags: &mut Diagnostics) -> Vec<Candidate<'a>> {
    let mut by_path: BTreeMap<String, &'a [u8]> = BTreeMap::new();
    for (path, bytes) in files {
        if !path.ends_with(".mkt") {
            continue;
        }
        if by_path.insert(path.to_string(), bytes).is_some() {
            diags.push(Diagnostic::error(
                codes::DUPLICATE_FILE,
                Span::DUMMY,
                format!("the source file `{path}` is given twice"),
            ));
        }
    }
    by_path.into_iter().map(|(path, bytes)| Candidate { path, bytes }).collect()
}

/// The source map of a package's files, numbered exactly as [`crate::check_package`] numbers
/// them (byte order of the paths of the `.mkt` inputs). Files that are not valid UTF-8 are
/// included with their text decoded lossily, for rendering only.
pub fn source_map(files: &[(&str, &[u8])]) -> SourceMap {
    let mut ignored = Diagnostics::new();
    let mut sm = SourceMap::new();
    for c in candidates(files, &mut ignored) {
        sm.add(c.path.clone(), String::from_utf8_lossy(c.bytes).into_owned());
    }
    sm
}

fn is_identifier(s: &str) -> bool {
    let mut chars = s.chars();
    match chars.next() {
        Some(c) if c.is_ascii_alphabetic() || c == '_' => {}
        _ => return false,
    }
    chars.all(|c| c.is_ascii_alphanumeric() || c == '_') && s != "_" && !crate::env::is_reserved(s)
}

pub(crate) fn load(files: &[(&str, &[u8])], linked: &[String], profile: crate::LanguageProfile, diags: &mut Diagnostics) -> Option<Loaded> {
    let cands = candidates(files, diags);
    let mut source_map = SourceMap::new();
    let mut paths = Vec::new();
    let mut asts = Vec::new();
    let mut coercions = Vec::new();
    // (module name, role) -> file
    let mut by_module: BTreeMap<(String, usize), FileId> = BTreeMap::new();
    let mut parse_failed = false;
    for (i, c) in cands.iter().enumerate() {
        let file = FileId(i as u32);
        let text = match makoto_syntax::decode_source(file, c.bytes) {
            Ok(t) => Some(t),
            Err(d) => {
                diags.push(d);
                parse_failed = true;
                None
            }
        };
        source_map.add(c.path.clone(), text.map(str::to_string).unwrap_or_else(|| String::from_utf8_lossy(c.bytes).into_owned()));
        paths.push(c.path.clone());
        let whole = Span::new(file, 0, 0);
        let Some(rest) = c.path.strip_prefix("src/") else {
            diags.push(Diagnostic::error(
                codes::MISPLACED_SOURCE,
                whole,
                format!("source file `{}` is outside `src/`; a 0.1 package keeps its modules directly in `src/`", c.path),
            ));
            asts.push(None);
            continue;
        };
        if rest.contains('/') {
            diags.push(Diagnostic::error(
                codes::MISPLACED_SOURCE,
                whole,
                format!("not supported in 0.1: nested modules (source file `{}` is in a subdirectory of `src/`)", c.path),
            ));
            asts.push(None);
            continue;
        }
        let Some((role, module)) = FileRole::from_path(&c.path) else {
            diags.push(Diagnostic::error(codes::BAD_MODULE_NAME, whole, format!("`{}` does not name a module file", c.path)));
            asts.push(None);
            continue;
        };
        if !is_identifier(module) {
            diags.push(Diagnostic::error(
                codes::BAD_MODULE_NAME,
                whole,
                format!("`{module}` (from `{}`) is not a valid module name", c.path),
            ));
            asts.push(None);
            continue;
        }
        let Some(text) = text else {
            asts.push(None);
            continue;
        };
        let (mut tree, pd) = makoto_syntax::parse_file(file, role, text);
        if pd.has_errors() {
            parse_failed = true;
        } else {
            // The parser accepts the 0.2 syntax (ch. 01 §8). A 0.1 package is checked against
            // the 0.1 language, and everything beyond it is refused with the 0.1 codes. A 0.2
            // package may use the services profile, less what this front end does not check
            // yet (`gate`).
            let beyond = match profile {
                crate::LanguageProfile::V0_1 => makoto_syntax::profile::constructs_beyond_0_1(&tree),
                crate::LanguageProfile::V0_2 => {
                    crate::derives::expand(&mut tree);
                    crate::fn_values::expand(&mut tree, text, diags, &mut coercions);
                    crate::gate::unchecked_constructs(&tree)
                }
            };
            if !beyond.is_empty() {
                parse_failed = true;
                beyond.into_iter().for_each(|d| diags.push(d));
            }
        }
        diags.extend(pd);
        by_module.insert((module.to_string(), role_slot(role)), file);
        asts.push(Some(tree));
    }
    if by_module.contains_key(&("lib".to_string(), role_slot(FileRole::Impl))) {
        let f = by_module[&("lib".to_string(), role_slot(FileRole::Impl))];
        diags.push(Diagnostic::error(
            codes::UNSUPPORTED_LIBRARY,
            Span::new(f, 0, 0),
            "not supported in 0.1: library packages (`src/lib.mkt`); 0.1 builds binary packages with root `src/main.mkt`",
        ));
    }
    let Some(&root) = by_module.get(&("main".to_string(), role_slot(FileRole::Impl))) else {
        diags.push(Diagnostic::error(
            codes::NO_ROOT_MODULE,
            Span::DUMMY,
            "the package has no root module `src/main.mkt` (0.1 builds binary packages only)",
        ));
        return None;
    };
    if parse_failed {
        // A file with parse errors has a partial tree; nothing is resolved or lowered.
        return None;
    }

    // Modules: the root, then the `mod` items of the root's implementation file.
    let mut modules = vec![ModuleSrc { name: "main".into(), files: [None; 3], decl_span: Span::DUMMY }];
    for (fid, tree) in asts.iter().enumerate() {
        let Some(tree) = tree else { continue };
        for item in &tree.items {
            let ItemKind::Mod(m) = &item.kind else { continue };
            if FileId(fid as u32) != root {
                diags.push(Diagnostic::error(
                    codes::MOD_OUTSIDE_ROOT,
                    item.span,
                    "`mod` declarations are allowed only in the root module `src/main.mkt` (not supported in 0.1: nested modules)",
                ));
                continue;
            }
            let name = &m.name.name;
            if name == "main" || modules.iter().any(|x| &x.name == name) {
                diags.push(Diagnostic::error(codes::DUPLICATE_MODULE, item.span, format!("module `{name}` is declared twice")));
                continue;
            }
            modules.push(ModuleSrc { name: name.clone(), files: [None; 3], decl_span: item.span });
        }
    }
    for name in linked {
        if !modules.iter().any(|m| &m.name == name) {
            modules.push(ModuleSrc { name: name.clone(), files: [None; 3], decl_span: Span::DUMMY });
        }
    }
    for m in modules.iter_mut() {
        for slot in 0..3 {
            m.files[slot] = by_module.get(&(m.name.clone(), slot)).copied();
        }
        if m.files[role_slot(FileRole::Impl)].is_none() {
            diags.push(Diagnostic::error(
                codes::MISSING_MODULE_FILE,
                m.decl_span,
                format!("module `{}` has no source file `src/{}.mkt`", m.name, m.name),
            ));
        }
    }
    for ((module, slot), file) in &by_module {
        if module == "lib" && *slot == role_slot(FileRole::Impl) {
            continue;
        }
        if !modules.iter().any(|m| &m.name == module) {
            diags.push(Diagnostic::error(
                codes::ORPHAN_FILE,
                Span::new(*file, 0, 0),
                format!("source file `{}` belongs to no declared module (declare it with `mod {module};` in `src/main.mkt`)", paths[file.0 as usize]),
            ));
        }
    }
    Some(Loaded { source_map, paths, asts, modules, coercions })
}
