//! Locate the native blst C headers and static archive for a checked host build.

use makoto_base::{Diagnostics, Span};
use std::{path::PathBuf, process::Command};

fn prefix() -> Result<PathBuf, Diagnostics> {
    let configured = std::env::var_os("MAKOTO_BLST_PREFIX");
    let candidates: Vec<PathBuf> = match configured {
        Some(path) => vec![path.into()],
        None => vec![
            #[cfg(not(feature = "installed-layout"))]
            PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../target/host-libs/blst"),
            PathBuf::from("/opt/homebrew/opt/blst"),
            PathBuf::from("/usr/local"),
        ],
    };
    candidates.into_iter().find(|p| {
        p.join("include/blst.h").is_file() && p.join("lib/libblst.a").is_file()
    }).ok_or_else(|| {
        let mut errors = Diagnostics::new();
        errors.error("C0712", Span::DUMMY,
            "native crypto requires the blst C archive and headers under MAKOTO_BLST_PREFIX");
        errors
    })
}

pub(crate) fn configure_cc(cmd: &mut Command) -> Result<(), Diagnostics> {
    cmd.arg("-I").arg(prefix()?.join("include"));
    Ok(())
}

pub(crate) fn configure_link(cmd: &mut Command) -> Result<(), Diagnostics> {
    cmd.arg(prefix()?.join("lib/libblst.a"));
    Ok(())
}
