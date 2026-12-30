//! `kamotsu fmt [--check]`: Misogi, the canonical formatter (`kotowari/05-toolchain.md` §9),
//! over every `.mkt` source of the package. With `--check` nothing is written and an
//! unformatted file is an error.

use super::{atomic::write_source, Ctx, FAILURE, SUCCESS};
use crate::codes;
use makoto_base::{Diagnostic, FileId, SourceMap, Span};

pub fn run(ctx: &Ctx, check: bool) -> i32 {
    let r = ctx.reporter;
    let snapshot = match ofuda::scan(&ctx.root) {
        Ok(s) => s,
        Err(d) => {
            ctx.diags(&d, &SourceMap::new());
            return FAILURE;
        }
    };
    let mut failed = false;
    let mut changed = 0;
    let mut total = 0;
    for (path, file) in snapshot.files().filter(|(p, _)| p.ends_with(".mkt")) {
        total += 1;
        // Misogi diagnostics refer only to the current file. Build its line
        // index on demand and release it before formatting the next file.
        let bytes = file.bytes();
        let id = FileId(0);
        let mut map = SourceMap::new();
        let text = match makoto_syntax::decode_source(id, bytes) {
            Ok(t) => t,
            Err(d) => {
                map.add(path, String::from_utf8_lossy(bytes).into_owned());
                r.diagnostic(&d, &map);
                failed = true;
                continue;
            }
        };
        match makoto_syntax::format_file(id, text) {
            Ok(formatted) if formatted == text => {}
            Ok(formatted) => {
                changed += 1;
                if check {
                    failed = true;
                    map.add(path, text);
                    r.diagnostic(&Diagnostic::error(codes::NOT_FORMATTED, Span::new(id, 0, 0), format!("`{path}` is not in canonical format (run `kamotsu fmt`)")), &map);
                } else if let Err(e) = write_source(&ctx.root, path, formatted.as_bytes()) {
                    failed = true;
                    r.diagnostic(&Diagnostic::error(codes::IO, Span::DUMMY, format!("cannot write `{path}`: {e}")), &map);
                } else {
                    r.status("Misogi", format!("formatted {path}"));
                }
            }
            Err(d) => {
                failed = true;
                map.add(path, text);
                r.diagnostics(&d, &map);
            }
        }
    }
    if check {
        r.status("Misogi", format!("{total} files checked, {changed} not in canonical format"));
    } else {
        r.status("Misogi", format!("{total} files, {changed} reformatted"));
    }
    if failed {
        FAILURE
    } else {
        SUCCESS
    }
}
