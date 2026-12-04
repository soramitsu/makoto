// Export original closed propositions alongside Ukehi's computed truth value.
use std::{env, fs, path::Path};
use ukehi::term::{and, app, eq, int, not, term_text, Bv, Carrier, Term};
use ukehi::{DefinitionBodies, Goal, GoalBinder, Hyp};

fn codec_cases(bodies: &DefinitionBodies) {
    assert_eq!(bodies.radix_codec_radix("payload", "var_bytes"), Some(128));
    assert!(bodies.prefix_codec("payload", "prefix").is_some());
    for (name, bytes, compact, value, end) in [
        ("var_bytes", vec![129, 1], true, 129, 2),
        ("prefix", vec![129, 1], true, 129, 2),
        ("prefix", vec![7, 1, 0, 0, 0, 0, 0, 0], false, 263, 8),
    ] {
        let decoded = Bv::new("value");
        let next = Bv::new("endpos");
        let data = Term::ListLit(Carrier::Int, bytes.into_iter().map(int).collect());
        let mut args = vec![data, int(0)];
        let mut bindings = vec![GoalBinder {
            bv: decoded.clone(),
            carrier: Carrier::Int,
            source: String::new(),
        }];
        if name == "prefix" {
            args.push(next.var());
            args.push(if compact { Term::BTrue } else { Term::BFalse });
            bindings.push(GoalBinder {
                bv: next.clone(),
                carrier: Carrier::Int,
                source: String::new(),
            });
        }
        args.push(decoded.var());
        let premise = app(
            Term::SpecFn {
                module: "payload".into(),
                name: name.into(),
            },
            args,
        );
        for altered in [false, true] {
            let claim = eq(decoded.var(), int(value + i32::from(altered)));
            let claim = if name == "prefix" {
                and(eq(next.var(), int(end)), claim)
            } else {
                claim
            };
            let mut goal = Goal {
                binders: bindings.clone(),
                hyps: vec![Hyp {
                    term: premise.clone(),
                    origin: String::new(),
                }],
                claim,
            };
            assert!(
                bodies.evaluate_encodings(&mut goal),
                "encoding made no progress"
            );
            assert_eq!(
                goal.claim,
                if altered { Term::False } else { Term::True },
                "{name} compact={compact}"
            );
        }
    }
}

fn main() {
    let args: Vec<_> = env::args_os().skip(1).collect();
    let [package, definitions, observations] = args.as_slice() else {
        panic!("expected package, definitions and observations paths")
    };
    let pkg = kamotsu::load(Path::new(package)).unwrap();
    let bodies = DefinitionBodies::from_program(pkg.program()).unwrap();
    codec_cases(&bodies);
    let generated = kamotsu::prove::generate_goals(&pkg).unwrap();
    fs::write(definitions, generated.bundle.defs).unwrap();
    let obligations = ukehi::enumerate(pkg.program()).unwrap();
    let roots = [
        "sha2::@example1#d.example.2",
        "sha2::@example2#d.example.2",
        "sha512::@example2#d.example.2",
        "literal::@example1#d.example.2",
        "literal::@example2#d.example.2",
        "payload::@example11#d.example.2",
        "payload::@example12#d.example.2",
        "simdutf8::@example3#d.example.2",
        "simdutf8::@example4#d.example.2",
    ];
    let mut cases = String::new();
    for (i, id) in roots.iter().enumerate() {
        let goal = &obligations.list.iter().find(|o| &o.id == id).unwrap().goal;
        assert!(goal.binders.is_empty() && goal.hyps.is_empty());
        let mut actual = goal.clone();
        bodies.compute(&mut actual);
        assert_eq!(actual.claim, Term::True, "{id}");
        actual = goal.clone();
        actual.claim = not(actual.claim);
        bodies.compute(&mut actual);
        assert_eq!(actual.claim, Term::False, "negated source proposition {id}");
        cases.push_str(&format!(
            "-- {id}\ntheorem case{i} : {} := by\n  ground_check\n\n",
            term_text(&goal.claim).unwrap()
        ));
    }
    fs::write(observations, cases).unwrap();
}
