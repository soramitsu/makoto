//! Observe complete ordered Ukehi rows for selected reviewed bodies.
use makoto_core::Program;
use std::{collections::BTreeSet, env, fs};
use ukehi::term::{Bid, Bv, Carrier, Op, Pat, Term};

include!("erased_printer.inc");

fn main() {
    let mut args = env::args_os().skip(1);
    let bytes = fs::read(args.next().unwrap()).unwrap();
    let p: Program = serde_json::from_slice(&bytes).unwrap();
    assert_eq!(p.to_canonical_json().unwrap().as_bytes(), bytes);
    makoto_validate::validate(&p).unwrap();
    let obs = ukehi::enumerate_with(&p, ukehi::Rules::V2).unwrap();
    assert!(obs.ledger.is_empty());
    for slot in args {
        let i: usize = slot.to_str().unwrap().parse().unwrap();
        let f = &p.fns[i];
        assert!(f.body.is_some());
        println!("function {i}");
        let mut count = 0;
        for o in &obs.list {
            if o.item_kind != ukehi::ItemKind::Function || o.item != f.name.to_string() {
                continue;
            }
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
            println!(
                "{id} [{}] [{}] {}",
                binders.join(" "),
                hyps.join(" "),
                term(&o.goal.claim, &ids, &[])
            );
            count += 1;
        }
        assert_ne!(count, 0);
    }
}
