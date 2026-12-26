//! Run as a disposable Ukehi example. The driver supplies the exact normal
//! form printer from data_goal.rs, without its synthetic program generator.
use makoto_core::Program;
use serde_json::json;
use std::{collections::BTreeSet, env, fs, path::Path};
use ukehi::term::{Bid, Bv, Carrier, Op, Pat, Term};

include!("real_goals_printer.inc");

fn observe(file: &Path, declarations: bool) {
    let bytes = fs::read(file).expect("read Core");
    let p: Program = serde_json::from_slice(&bytes).expect("parse Core");
    assert!(
        p.to_canonical_json().unwrap().as_bytes() == bytes,
        "noncanonical Core at {}",
        file.display()
    );
    assert_eq!(file.file_stem().unwrap().to_str().unwrap(), p.package);
    makoto_validate::validate(&p).expect("production Core validation");
    // These programs use 0.1. Check the V2 enumeration used in data_goal.rs
    // against the V1 statements. Use only V1 digests for Windows receipts.
    let obs = ukehi::enumerate_with(&p, ukehi::Rules::V1).expect("0.1 obligations");
    let v2 = ukehi::enumerate_with(&p, ukehi::Rules::V2).expect("0.2 obligations");
    assert!(obs.ledger.is_empty() && v2.ledger.is_empty());
    let bundle = ukehi::emit(&p, &obs).expect("emit V1 statements");
    // Internal binder IDs are fresh on each enumeration. Compare the
    // canonical statements and IDs in order before using the V2 terms.
    let second = ukehi::emit(&p, &v2).expect("emit V2 statements");
    assert_eq!(obs.list.len(), bundle.goal_names.len());
    assert_eq!(obs.list.len(), v2.list.len());
    assert_eq!(v2.list.len(), second.goal_names.len());
    for (a, b) in obs.list.iter().zip(&v2.list) {
        assert_eq!(a.id, b.id);
        assert_eq!(a.item, b.item);
        assert_eq!(a.item_kind, b.item_kind);
        assert_eq!(a.class, b.class);
    }
    for (a, b) in bundle.goal_names.iter().zip(&second.goal_names) {
        assert!(
            a.id == b.id && a.statement == b.statement,
            "V1/V2 difference for {}",
            a.id
        );
    }
    let mut bodies = Vec::new();
    for (i, f) in p.fns.iter().enumerate() {
        if f.body.is_some() {
            bodies.push(json!({"id":i, "name":f.name.to_string()}));
        }
    }
    let mut rows = Vec::new();
    for (o, statement) in v2.list.iter().zip(&bundle.goal_names) {
        assert_eq!(o.id, statement.id);
        let printed = if o.item_kind == ukehi::ItemKind::Function || declarations {
            let ids: Vec<Bid> = o.goal.binders.iter().map(|b| b.bv.id).collect();
            assert_eq!(ids.iter().collect::<BTreeSet<_>>().len(), ids.len());
            let id = o.id.strip_prefix(&o.item).unwrap();
            let binders: Vec<_> = o
                .goal
                .binders
                .iter()
                .map(|b| format!("{}:{}", b.bv.spelling(), carrier(&b.carrier)))
                .collect();
            let hyps: Vec<_> = o
                .goal
                .hyps
                .iter()
                .map(|h| term(&h.term, &ids, &[]))
                .collect();
            Some(format!(
                "{id} [{}] [{}] {}",
                binders.join(" "),
                hyps.join(" "),
                term(&o.goal.claim, &ids, &[])
            ))
        } else {
            None
        };
        rows.push(
            json!({"id":o.id, "kind":o.item_kind, "item":o.item, "class":o.class,
                         "goal":statement.digest.to_string(), "text":printed}),
        );
    }
    let record = json!({
        "name":p.package, "core":p.digest().unwrap().to_string(), "entry":p.entry.unwrap().index(),
        "definitions":bundle.definitions_digest.to_string(), "prelude":bundle.prelude_digest.to_string(),
        "bodies":bodies, "goals":rows,
    });
    fs::write(
        file.with_extension("ukehi"),
        serde_json::to_vec(&record).unwrap(),
    )
    .unwrap();
}

fn main() {
    let mut declarations = false;
    for file in env::args_os().skip(1) {
        if file == "--declarations" {
            declarations = true;
        } else {
            observe(Path::new(&file), declarations);
        }
    }
}
