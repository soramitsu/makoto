//! `kamotsu build`: compile a proved package and retain runtime safety checks in debug output.

use super::{exit_for, Ctx, FAILURE, SUCCESS};
use crate::codes;
use crate::history::{Execution, Step};
use makoto_base::{Diagnostic, Span};

pub fn run(ctx: &Ctx) -> i32 {
    run_with_report(ctx, false)
}

pub fn run_with_report(ctx: &Ctx, explain_performance: bool) -> i32 {
    Execution::build(ctx, |history| build(ctx, history, explain_performance))
}

fn build(ctx: &Ctx, history: &mut Execution, explain_performance: bool) -> i32 {
    let r = ctx.reporter;
    let Some(pkg) = history.load(ctx, None, false) else { return FAILURE };
    let verified = match crate::compiler::check_recorded(ctx, &pkg, Some(history)) {
        Ok(verified) => verified,
        Err(status) => return status,
    };
    if pkg.manifest.library.is_some() {
        r.status("Kamotsu", "source library proved; its modules build into each consuming executable");
        if explain_performance {
            super::performance::report(ctx, &verified, makoto_cgen::Mode::Checked, None);
        }
        return SUCCESS;
    }
    history.enter(Step::Native);
    let recipe = match crate::native::recipe() {
        Ok(x) => x,
        Err(d) => {
            ctx.diags(&d, &pkg.map);
            return exit_for(&d);
        }
    };
    history.recipe(&recipe);
    let work = match crate::native::WorkDir::create(&ctx.target().join("kamotsu/checked")) {
        Ok(work) => work,
        Err(error) => {
            r.diagnostic(&Diagnostic::error(codes::IO, Span::DUMMY, format!("cannot create native build directory: {error}")), &pkg.map);
            return FAILURE;
        }
    };
    let built = match crate::native::build_checked(&verified, &recipe, work.path()) {
        Ok(b) => b,
        Err(d) => {
            ctx.diags(&d, &pkg.map);
            return exit_for(&d);
        }
    };
    history.generated_c(built.generated_c);
    r.status("Makotoc", "native code generated (trusted back end, stage S0; checked build: runtime safety checks preserve each fault site)");
    history.enter(Step::Publish);
    let dest_dir = ctx.target().join("debug");
    #[cfg(windows)]
    if let Err(e) = crate::windows_fs::check_component(pkg.name()) {
        r.diagnostic(&Diagnostic::error(codes::IO, Span::DUMMY, format!("invalid executable name: {e}")), &pkg.map);
        return FAILURE;
    }
    let dest = if recipe.target().is_windows() { dest_dir.join(format!("{}.exe", pkg.name())) } else { dest_dir.join(pkg.name()) };
    let publish = std::fs::create_dir_all(&dest_dir)
        .and_then(|_| set_executable(&built.path))
        .and_then(|_| std::fs::rename(&built.path, &dest));
    if let Err(e) = publish {
        r.diagnostic(&Diagnostic::error(codes::IO, Span::DUMMY, format!("cannot write {}: {e}", dest.display())), &pkg.map);
        return FAILURE;
    }
    r.status("cc", format!("linked {} ({} bytes, {})", dest.display(), built.size, built.digest));
    if explain_performance {
        super::performance::report(ctx, &verified, makoto_cgen::Mode::Checked, Some((built.generated_c, work.path())));
    }
    SUCCESS
}

#[cfg(unix)]
pub fn set_executable(path: &std::path::Path) -> std::io::Result<()> {
    use std::os::unix::fs::PermissionsExt;
    let mut perm = std::fs::metadata(path)?.permissions();
    perm.set_mode(0o755);
    std::fs::set_permissions(path, perm)
}

#[cfg(windows)]
pub fn set_executable(_path: &std::path::Path) -> std::io::Result<()> {
    Ok(())
}
