//! Print a checked package's Ukehi definitions for independent Lean proofs.
use std::path::PathBuf;

fn main() -> Result<(), String> {
    let mut args = std::env::args_os().skip(1);
    let package = args
        .next()
        .filter(|_| args.next().is_none())
        .ok_or("usage: emit_lean_defs <package>")?;
    let package = kamotsu::package::load(&PathBuf::from(package))
        .map_err(|error| error.diagnostics.render(&error.map))?;
    let generated =
        kamotsu::prove::generate(&package).map_err(|error| error.render(&package.map))?;
    print!("{}", generated.bundle.defs);
    Ok(())
}
