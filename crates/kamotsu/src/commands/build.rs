//! `kamotsu build`: the checked build (`kotowari/05-toolchain.md` §7.1). Every `bounds`,
//! `overflow`, `div_zero`, `shift` and `unreachable` site becomes a runtime test that reports
//! the obligation id and span and aborts. No proofs are required, and the result is not a
//! release: it has no Ofuda.

use super::{exit_for, write_atomic, Ctx, FAILURE, SUCCESS};
use crate::codes;
use makoto_base::{Diagnostic, Span};
use makoto_cgen::Mode;

pub fn run(ctx: &Ctx) -> i32 {
    let r = ctx.reporter;
    let Some(pkg) = ctx.load() else { return FAILURE };
    if pkg.manifest.library.is_some() {
        r.status("Kamotsu", "source library checked; its modules build into each consuming executable");
        return SUCCESS;
    }
    let recipe = match crate::native::recipe() {
        Ok(x) => x,
        Err(d) => {
            ctx.diags(&d, &pkg.map);
            return exit_for(&d);
        }
    };
    let work = ctx.target().join("kamotsu/checked");
    let built = match crate::native::build(pkg.program(), Mode::Checked, &recipe, &work) {
        Ok(b) => b,
        Err(d) => {
            ctx.diags(&d, &pkg.map);
            return exit_for(&d);
        }
    };
    r.status("Makotoc", "native code generated (trusted back end, stage S0; checked build: runtime safety checks preserve each fault site)");
    let dest_dir = ctx.target().join("debug");
    let dest = dest_dir.join(pkg.name());
    let publish = std::fs::create_dir_all(&dest_dir)
        .and_then(|_| std::fs::read(&built.path))
        .and_then(|bytes| write_atomic(&dest, &bytes))
        .and_then(|_| set_executable(&dest));
    let _ = std::fs::remove_file(&built.path);
    if let Err(e) = publish {
        r.diagnostic(&Diagnostic::error(codes::IO, Span::DUMMY, format!("cannot write {}: {e}", dest.display())), &pkg.map);
        return FAILURE;
    }
    r.status("cc", format!("linked {} ({} bytes, {}); not a release", dest.display(), built.size, built.artifact));
    SUCCESS
}

pub fn set_executable(path: &std::path::Path) -> std::io::Result<()> {
    use std::os::unix::fs::PermissionsExt;
    let mut perm = std::fs::metadata(path)?.permissions();
    perm.set_mode(0o755);
    std::fs::set_permissions(path, perm)
}
