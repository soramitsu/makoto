//! Compare the nested function targets exported by Lean with E0910.
//! Every isolated query retains only the source body and a single return
//! edge. Other diagnostics are expected on these deliberately incomplete
//! graphs. The unmodified input must pass the complete validator.
use makoto_core::{FnId, Program};
use makoto_validate::{build::call, validate, validate::E_CALL_GRAPH};
use std::{collections::BTreeSet, env, fs, io, process};

fn cycle(p: &Program) -> bool {
    validate(p).err().unwrap_or_default().iter().any(|d| {
        d.code == E_CALL_GRAPH
            && d.message
                .contains("function call cycle through more than one item: ")
    })
}

fn main() {
    let mut edges = BTreeSet::new();
    for line in io::stdin().lines() {
        let line = line.unwrap();
        let mut words = line.split_whitespace();
        let name = words.next().unwrap().to_owned();
        let i: usize = words.next().unwrap().parse().unwrap();
        let j: usize = words.next().unwrap().parse().unwrap();
        assert!(words.next().is_none());
        assert!(edges.insert((name, i, j)), "duplicate reference edge");
    }
    let mut pairs = 0;
    let mut packages = 0;
    let mut functions = 0;
    let mut mutated = 0;
    for path in env::args().skip(1) {
        let p: Program = serde_json::from_slice(&fs::read(&path).unwrap()).unwrap();
        // Core carries no profile tag. Preserve the legacy scratch rule
        // for 0.1 programs in the Windows corpus.
        validate(&p).unwrap();
        let mut q = p.clone();
        for f in &mut q.fns {
            f.body = None;
        }
        for i in 0..p.fns.len() {
            q.fns[i].body = p.fns[i].body.clone();
            for j in 0..p.fns.len() {
                let seen = edges.remove(&(p.package.clone(), i, j));
                if i == j {
                    continue;
                }
                pairs += 1;
                // A nonself cycle in q exists exactly when i calls j.
                let back = vec![call(None, FnId(i as u32), vec![])];
                q.fns[j].body = Some(back.clone());
                if cycle(&q) != seen {
                    eprintln!("function graph mismatch {} {i} {j}", p.package);
                    process::exit(2);
                }
                q.fns[j].body = None;
                if seen {
                    // Also compare the mutation in ValidatorBridgeProbe,
                    // retaining every other body in the original program.
                    let mut r = p.clone();
                    r.fns[j].body = Some(back);
                    assert!(cycle(&r), "unreported cycle {} {i} {j}", p.package);
                    mutated += 1;
                }
            }
            q.fns[i].body = None;
        }
        packages += 1;
        functions += p.fns.len();
    }
    assert!(edges.is_empty(), "unknown reference edges");
    println!("Rust E0910: {packages} programs, {functions} functions, {pairs} ordered pairs, {mutated} reverse edges refused");
}
