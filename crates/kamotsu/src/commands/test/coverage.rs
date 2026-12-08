//! Project the interpreted statement spans back onto the root package's source lines.

use crate::commands::{write_atomic, Ctx};
use crate::package::Package;
use makoto_base::Span;
use ofuda::Role;
use serde_json::json;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;
use std::io;
use std::path::Path;

pub(super) fn write(
    ctx: &Ctx,
    pkg: &Package,
    spans: impl IntoIterator<Item = (Span, bool)>,
    path: &Path,
    relative_to: &Path,
) -> io::Result<()> {
    // Linking flattens the module files of dependencies into the same source map.
    // Library packages also get a synthetic main which is absent from the inventory.
    let dependencies: BTreeSet<_> = pkg.dependencies.values()
        .flat_map(|dependency| &dependency.modules).map(String::as_str).collect();
    let owned: BTreeSet<_> = pkg.inventory.files.iter()
        .filter(|f| f.role == Role::Module)
        .filter(|f| Path::new(&f.path).file_stem().and_then(|s| s.to_str())
            .is_some_and(|module| !dependencies.contains(module)))
        .map(|f| f.path.as_str()).collect();
    let mut files: BTreeMap<&str, BTreeMap<u32, bool>> = BTreeMap::new();
    for (span, hit) in spans {
        if let Some(file) = pkg.map.file(span.file) {
            if owned.contains(file.path.as_str()) {
                let line = file.line_col(span.lo).line;
                *files.entry(&file.path).or_default().entry(line).or_default() |= hit;
            }
        }
    }

    // Keep monorepo paths distinct in a combined LCOV report. A frozen source
    // object can be tested from a control directory without a source checkout.
    let mut prefix = String::new();
    if !pkg.source_lock.as_ref().is_some_and(|lock| lock.packages.contains_key(pkg.name())) {
        let cwd = relative_to.canonicalize()?;
        if let Ok(relative) = pkg.root.strip_prefix(cwd) {
            for component in relative.iter() {
                let name = component.to_str().filter(|s| !s.contains(['\r', '\n']))
                    .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "source path cannot be represented in LCOV"))?;
                prefix.push_str(name);
                prefix.push('/');
            }
        }
    }
    let mut report = String::new();
    let mut total = 0;
    let mut covered = 0;
    for (source, lines) in files {
        writeln!(report, "SF:{prefix}{source}").unwrap();
        let hits = lines.values().filter(|&&hit| hit).count();
        for (line, hit) in &lines {
            writeln!(report, "DA:{line},{}", u8::from(*hit)).unwrap();
        }
        writeln!(report, "LF:{}\nLH:{hits}\nend_of_record", lines.len()).unwrap();
        total += lines.len();
        covered += hits;
    }
    if let Some(parent) = path.parent().filter(|p| !p.as_os_str().is_empty()) {
        std::fs::create_dir_all(parent)?;
    }
    write_atomic(path, report.as_bytes())?;
    let summary = if total == 0 {
        "no executable source lines".to_owned()
    } else {
        format!("{covered}/{total} executable lines ({:.2}%)", covered as f64 * 100.0 / total as f64)
    };
    ctx.reporter.status("Coverage", format!("{summary}, report {}", path.display()));
    ctx.reporter.record("coverage", json!({ "covered": covered, "total": total, "report": path }));
    Ok(())
}

#[cfg(test)]
mod parallel_map;
