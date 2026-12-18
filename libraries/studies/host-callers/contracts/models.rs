//! Print the checked algorithm for review. Never writes a source declaration.
//! Give a package path and an optional directory for canonical JSON graphs.
//! Standard input lists qualified function names, one per line. This also
//! works before adding pins. Compare the output with models.tsv before use.
use kamotsu::package;
use makoto_core::{contract_model_bytes, contract_model_digest, FnId};
use std::{collections::BTreeSet, env, fs, io, path::PathBuf};

fn main() {
    let mut args = env::args_os().skip(1);
    let root = PathBuf::from(args.next().expect("expected package directory"));
    let output = args.next().map(PathBuf::from);
    assert!(args.next().is_none());
    let package = package::load(&root).expect("cannot load checked program");
    let p = package.program();
    let names: BTreeSet<String> = io::stdin().lines().map(Result::unwrap).collect();
    let mut records = BTreeSet::new();
    for (i, f) in p.fns.iter().enumerate() {
        let name = f.name.to_string();
        if !names.contains(&name) {
            continue;
        }
        let id = FnId(i as u32);
        let pin = contract_model_digest(p, id).unwrap_or_else(|| panic!("no pure model for {name}"));
        if let Some(dir) = &output {
            fs::write(dir.join(format!("{pin}.json")), contract_model_bytes(p, id).unwrap()).unwrap();
        }
        records.insert(format!("{name}\tsha256:{pin}"));
    }
    for record in records {
        println!("{record}");
    }
}
