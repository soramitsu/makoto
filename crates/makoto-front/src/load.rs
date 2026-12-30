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

/// The source files among the inputs, sorted by path bytes, with the diagnostics about
/// misplaced or duplicate paths.
fn candidates<'a>(files: &[(&'a str, &'a [u8])], diags: &mut Diagnostics) -> BTreeMap<&'a str, &'a [u8]> {
    let mut by_path = BTreeMap::new();
    for &(path, bytes) in files {
        if !path.ends_with(".mkt") {
            continue;
        }
        if by_path.insert(path, bytes).is_some() {
            diags.push(Diagnostic::error(
                codes::DUPLICATE_FILE,
                Span::DUMMY,
                format!("the source file `{path}` is given twice"),
            ));
        }
    }
    by_path
}

/// The source map of a package's files, numbered exactly as [`crate::check_package`] numbers
/// them (byte order of the paths of the `.mkt` inputs). Files that are not valid UTF-8 are
/// included with their text decoded lossily, for rendering only.
pub fn source_map(files: &[(&str, &[u8])]) -> SourceMap {
    let mut ignored = Diagnostics::new();
    let mut sm = SourceMap::new();
    for (path, bytes) in candidates(files, &mut ignored) {
        sm.add(path, String::from_utf8_lossy(bytes).into_owned());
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
    #[derive(Default)]
    struct ModuleFiles {
        files: [Option<FileId>; 3],
        declared: bool,
    }
    let cands = candidates(files, diags);
    let mut source_map = SourceMap::new();
    let mut paths = Vec::with_capacity(cands.len());
    let mut asts = Vec::with_capacity(cands.len());
    let mut coercions = Vec::new();
    let mut by_module: BTreeMap<&str, ModuleFiles> = BTreeMap::new();
    let mut parse_failed = false;
    for (i, (path, bytes)) in cands.into_iter().enumerate() {
        let file = FileId(i as u32);
        let text = match makoto_syntax::decode_source(file, bytes) {
            Ok(t) => Some(t),
            Err(d) => {
                diags.push(d);
                parse_failed = true;
                None
            }
        };
        source_map.add(path, text.map(str::to_string).unwrap_or_else(|| String::from_utf8_lossy(bytes).into_owned()));
        paths.push(path.to_string());
        let whole = Span::new(file, 0, 0);
        let Some(rest) = path.strip_prefix("src/") else {
            diags.push(Diagnostic::error(
                codes::MISPLACED_SOURCE,
                whole,
                format!("source file `{path}` is outside `src/`; a 0.1 package keeps its modules directly in `src/`"),
            ));
            asts.push(None);
            continue;
        };
        if rest.contains('/') {
            diags.push(Diagnostic::error(
                codes::MISPLACED_SOURCE,
                whole,
                format!("not supported in 0.1: nested modules (source file `{path}` is in a subdirectory of `src/`)"),
            ));
            asts.push(None);
            continue;
        }
        let Some((role, module)) = FileRole::from_path(path) else {
            diags.push(Diagnostic::error(codes::BAD_MODULE_NAME, whole, format!("`{path}` does not name a module file")));
            asts.push(None);
            continue;
        };
        if !is_identifier(module) {
            diags.push(Diagnostic::error(
                codes::BAD_MODULE_NAME,
                whole,
                format!("`{module}` (from `{path}`) is not a valid module name"),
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
        by_module.entry(module).or_default().files[role_slot(role)] = Some(file);
        asts.push(Some(tree));
    }
    let implementation = role_slot(FileRole::Impl);
    if let Some(f) = by_module.get("lib").and_then(|m| m.files[implementation]) {
        diags.push(Diagnostic::error(
            codes::UNSUPPORTED_LIBRARY,
            Span::new(f, 0, 0),
            "not supported in 0.1: library packages (`src/lib.mkt`); 0.1 builds binary packages with root `src/main.mkt`",
        ));
    }
    let Some(root) = by_module.get("main").and_then(|m| m.files[implementation]) else {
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

    // Use the same index for declarations and companions, including a slot
    // for missing files. The vector keeps declaration order for Core.
    let mut modules = Vec::with_capacity(by_module.len());
    let mut declare = |name, decl_span| {
        let entry = by_module.entry(name).or_default();
        if entry.declared {
            return false;
        }
        entry.declared = true;
        modules.push(ModuleSrc { name: name.to_owned(), files: entry.files, decl_span });
        true
    };
    declare("main", Span::DUMMY);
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
            if !declare(name, item.span) {
                diags.push(Diagnostic::error(codes::DUPLICATE_MODULE, item.span, format!("module `{name}` is declared twice")));
            }
        }
    }
    for name in linked {
        declare(name, Span::DUMMY);
    }
    for m in &modules {
        if m.files[implementation].is_none() {
            diags.push(Diagnostic::error(
                codes::MISSING_MODULE_FILE,
                m.decl_span,
                format!("module `{}` has no source file `src/{}.mkt`", m.name, m.name),
            ));
        }
    }
    for (module, entry) in by_module {
        if entry.declared {
            continue;
        }
        for (slot, file) in entry.files.into_iter().enumerate() {
            let Some(file) = file else { continue };
            if module == "lib" && slot == implementation {
                continue;
            }
            diags.push(Diagnostic::error(
                codes::ORPHAN_FILE,
                Span::new(file, 0, 0),
                format!("source file `{}` belongs to no declared module (declare it with `mod {module};` in `src/main.mkt`)", paths[file.0 as usize]),
            ));
        }
    }
    Some(Loaded { source_map, paths, asts, modules, coercions })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::LanguageProfile;

    #[test]
    fn linked_duplicates_preserve_declaration_order_and_companion_ids() {
        let files: &[(&str, &[u8])] = &[
            ("src/z.mkt", b""),
            ("src/a.spec.mkt", b""),
            ("src/main.mkt", b"mod z; fn main() {}"),
            ("src/a.proof.mkt", b""),
            ("src/a.mkt", b""),
        ];
        let linked = ["a".into(), "main".into(), "z".into(), "a".into()];
        let mut diags = Diagnostics::new();
        let loaded = load(files, &linked, LanguageProfile::V0_1, &mut diags).unwrap();
        assert!(diags.is_empty(), "{diags:?}");
        let names: Vec<_> = loaded.modules.iter().map(|m| m.name.as_str()).collect();
        assert_eq!(names, ["main", "z", "a"]);
        assert_eq!(loaded.modules[2].files, [Some(FileId(2)), Some(FileId(0)), Some(FileId(1))]);
        assert_eq!(loaded.modules[1].decl_span.file, FileId(3));
        assert!(loaded.modules[2].decl_span.is_dummy());
    }

    #[test]
    fn missing_declarations_and_orphans_keep_their_diagnostic_order() {
        let files: &[(&str, &[u8])] = &[
            ("src/orphan.proof.mkt", b""),
            ("src/main.mkt", b"mod z; mod z; mod main; fn main() {}"),
            ("src/orphan.mkt", b""),
            ("src/orphan.spec.mkt", b""),
            ("src/z.spec.mkt", b""),
        ];
        let mut diags = Diagnostics::new();
        let linked = ["z".into(), "missing".into(), "missing".into()];
        load(files, &linked, LanguageProfile::V0_1, &mut diags).unwrap();
        let findings: Vec<_> = diags.iter().map(|d| (d.code.as_str(), d.span.file)).collect();
        assert_eq!(findings, [
            (codes::DUPLICATE_MODULE, FileId(0)),
            (codes::DUPLICATE_MODULE, FileId(0)),
            (codes::MISSING_MODULE_FILE, FileId(0)),
            (codes::MISSING_MODULE_FILE, Span::DUMMY.file),
            (codes::ORPHAN_FILE, FileId(3)),
            (codes::ORPHAN_FILE, FileId(1)),
            (codes::ORPHAN_FILE, FileId(2)),
        ]);
    }
}
