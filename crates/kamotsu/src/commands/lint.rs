//! `kamotsu lint`: Harae (`kotowari/05-toolchain.md` §9). Untrusted; exit status 1 when any
//! lint fires.

use super::{Ctx, FAILURE, SUCCESS};
use makoto_base::FileId;

pub fn run(ctx: &Ctx) -> i32 {
    run_with_options(ctx, false)
}

pub fn run_with_options(ctx: &Ctx, deny_division: bool) -> i32 {
    let r = ctx.reporter;
    let Some(pkg) = ctx.load() else { return FAILURE };
    let sources: Vec<_> = pkg
        .program()
        .files
        .iter()
        .enumerate()
        .filter_map(|(i, path)| pkg.snapshot.get(path).map(|bytes| (FileId(i as u32), String::from_utf8_lossy(bytes))))
        .collect();
    let srcs: Vec<harae::Source> = sources.iter().map(|(f, t)| harae::Source { file: *f, text: t }).collect();
    let found = harae::lint_with_options(pkg.program(), &srcs, deny_division);
    for d in &found {
        r.diagnostic(d, &pkg.map);
    }
    r.status("Harae", format!("{} lints", found.len()));
    if found.is_empty() {
        SUCCESS
    } else {
        FAILURE
    }
}
