// Compiled next to the declaration initialization prefix from translate.
use ukehi::{GoalBinder, Hyp};
use ukehi::term::Bv;

fn list_tag(carrier: &Carrier) -> usize {
    match carrier {
        Carrier::Int => 0, Carrier::Bool => 1, Carrier::Prop => 2,
        Carrier::List(element) if **element == Carrier::Int => 3,
        _ => panic!("unexpected test carrier"),
    }
}

fn observe(ids: &[u64], kinds: &[usize], hyps: usize) {
    let binders = ids.iter().zip(kinds).map(|(&id, &tag)| {
        let mut bv = Bv::new("same_spelling");
        bv.id = id;
        let carrier = match tag {
            0 => Carrier::Int, 1 => Carrier::Bool, 2 => Carrier::Prop,
            3 => Carrier::List(Box::new(Carrier::Int)),
            4 => Carrier::List(Box::new(Carrier::Bool)),
            5 => Carrier::List(Box::new(Carrier::Prop)),
            6 => Carrier::List(Box::new(Carrier::List(Box::new(Carrier::Int)))),
            7 => Carrier::Option(Box::new(Carrier::Int)),
            8 => Carrier::Named { module: "m".into(), name: "Rec".into() },
            _ => Carrier::Unit,
        };
        GoalBinder { bv, carrier, source: String::new() }
    }).collect();
    let goal = Goal { binders, hyps: vec![Hyp { term: Term::True, origin: String::new() }; hyps],
                      claim: Term::True };
    match extracted(&goal) {
        Err(_) => println!("refused"),
        Ok(ctx) => {
            assert!(ctx.locals.is_empty() && ctx.columns.is_empty() && ctx.length_facts.is_empty()
                && ctx.formulas.is_empty() && ctx.interned.is_empty() && ctx.terms == 0);
            let probes = if ids.len() < 16 { ids.to_vec() }
                         else { vec![ids[0], ids[ids.len()/2], *ids.last().unwrap()] };
            let cells: Vec<_> = probes.into_iter().chain([1000000]).map(|id| {
                match ctx.bound.get(&id) {
                    None => "-".to_owned(),
                    Some((p, t)) => {
                        let tag = match t { Sort::Int => 0, Sort::Bool => 1, Sort::Prop => 2,
                            Sort::List(e) => 3 + list_tag(e), Sort::Other(_) => 7 };
                        format!("{p}/{tag}")
                    }
                }
            }).collect();
            println!("{}:{}", ctx.width, cells.join(","));
        }
    }
}

pub(super) fn cases() {
    observe(&[9,81,7,51,3,5,0,44,108,1], &(0..10).collect::<Vec<_>>(), 0);
    observe(&[5,1,5], &[0,1,2], 0);
    observe(&[2,2], &[7,8], 0);
    observe(&[], &[], 128);
    observe(&[], &[], 129);
    for (n, h) in [(1,127),(63,128),(64,128),(65,128),(4095,128),(4096,128),(4097,128),(4096,129)] {
        let ids: Vec<_> = (0..n).rev().map(|i| (7*i+4) as u64).collect();
        let tags: Vec<_> = (0..n).map(|i| i%10).collect();
        observe(&ids,&tags,h);
    }
}
