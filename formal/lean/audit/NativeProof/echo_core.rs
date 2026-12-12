// Export only front-end validated Core. No package execution or proof admission.
use std::{env, io, path::Path};

fn main() {
    let path = env::args_os().nth(1).expect("echo package path");
    let Ok(pkg) = kamotsu::package::load(Path::new(&path)) else {
        panic!("cannot load the echo package");
    };
    serde_json::to_writer(io::stdout(), pkg.program()).expect("serialize validated Core");
}
