// The Python driver supplies the production classifier and its exact cell
// interval methods, and links this adapter to Cargo's ordinary Ukehi library.
use std::{env, fs, path::Path};

mod native_proof {
    pub mod instances {
        use ukehi::term::{int, le, Bv, Op, Term};
        include!("interval.rs");
    }

    use std::collections::BTreeSet;
    use ukehi::term::{app, eq, infix, int, le, lt, seq_get, Bv, Carrier, Op, Term};
    use ukehi::DefinitionBodies;
    include!("classify.rs");
    include!("publication.rs");

    pub fn check(defs: &DefinitionBodies) {
        for (name, expected) in [
            ("capacity", Form::Power),
            ("digits", Form::Marked),
            ("groups", Form::Length(128)),
            ("var_bytes", Form::Shortest(128)),
        ] {
            let head = Term::SpecFn {
                module: "payload".into(),
                name: name.into(),
            };
            assert_eq!(form(defs, &head), Some(expected), "{name}");
        }
        assert_eq!(defs.radix_codec_radix("payload", "var_bytes"), Some(128));
        assert_eq!(
            defs.prefix_codec("payload", "prefix"),
            Some(("payload".into(), "var_bytes".into()))
        );
    }
}

fn main() {
    let args: Vec<_> = env::args_os().skip(1).collect();
    let [input, output, extra @ ..] = args.as_slice() else {
        panic!("expected package and output paths")
    };
    let pkg = kamotsu::package::load(Path::new(input)).unwrap();
    let defs = ukehi::DefinitionBodies::from_program(pkg.program()).unwrap();
    match extra {
        [] => native_proof::check(&defs),
        [observed] => {
            let rows = native_proof::publications(&defs, &pkg);
            let json = serde_json::to_vec(&rows).unwrap();
            fs::write(observed, json).unwrap();
        }
        _ => panic!("expected package, output, and optional publication inventory"),
    }
    let generated = kamotsu::prove::generate_goals(&pkg).unwrap();
    fs::write(output, generated.bundle.defs).unwrap();
}
