//! Compare the admitted read surface with evaluation of the emitted guarded
//! source on concrete lists, including lists outside its element domain.
use ukehi::term::{app, eq, int, Carrier, Term};
use ukehi::{DefinitionBodies, Goal};

fn table(body: &str) -> DefinitionBodies {
    let source = format!("spec fn mix(v:int,byte:int)->int {{v+byte}}\n\
        spec fn fold(s:Seq<u8>,a:int,b:int)->int requires 0<=a<=b<=s.len() decreases b-a {{ {body} }}");
    let package = makoto_front::check_package(
        &[
            ("src/main.mkt", b"fn main() {}"),
            ("src/main.spec.mkt", source.as_bytes()),
        ],
        &makoto_front::Options {
            package: "fold-audit".into(),
            granted: None,
        },
    )
    .unwrap();
    DefinitionBodies::from_program(&package.program).unwrap()
}

fn source_result(
    defs: &DefinitionBodies,
    bytes: &[i128],
    start: i128,
    end: i128,
    value: i128,
) -> bool {
    let call = app(
        Term::SpecFn {
            module: "main".into(),
            name: "fold".into(),
        },
        vec![
            Term::ListLit(Carrier::Int, bytes.iter().copied().map(int).collect()),
            int(start),
            int(end),
        ],
    );
    let mut goal = Goal {
        binders: vec![],
        hyps: vec![],
        claim: eq(call, int(value)),
    };
    defs.compute(&mut goal);
    assert!(
        matches!(goal.claim, Term::True | Term::False),
        "unreduced source {:?}",
        goal.claim
    );
    goal.claim == Term::True
}

#[test]
fn admitted_source_footprints_match_guarded_evaluation_and_refuse_changed_reads() {
    let valid = "if b==a {0} else {mix(fold(s,a,b-1),s[b-1] as int)}";
    let defs = table(valid);
    let footprint = defs.fold_footprint("main", "fold").unwrap();
    assert!(footprint.shifted);
    assert_eq!(
        footprint.element_ranges.into_iter().collect::<Vec<_>>(),
        vec![(0, 255)]
    );
    for first in 0..=2 {
        for second in 0..=2 {
            let expected = first + second;
            assert!(source_result(&defs, &[7, first, second], 1, 3, expected));
            assert!(source_result(
                &defs,
                &[first, second, 13, 4],
                0,
                2,
                expected
            ));
            assert!(!source_result(
                &defs,
                &[first, second + 1, 13, 4],
                0,
                2,
                expected
            ));
            assert!(source_result(&defs, &[7, first, second], 1, 1, 0));
        }
    }
    // Violating u8 outside the compared slice still selects the emitted
    // totalization default. This is the separate whole-list domain premise.
    assert!(source_result(&defs, &[1, 2, 999], 0, 2, 0));
    assert!(source_result(&defs, &[1, 2, 255], 0, 2, 3));
    let position = table(&valid.replace("{0}", "{a}"));
    assert!(!position.fold_footprint("main", "fold").unwrap().shifted);
    assert!(source_result(&position, &[9, 2], 1, 2, 3));
    assert!(source_result(&position, &[2, 9], 0, 1, 2));
    let wrong = table(&valid.replace("s[b-1]", "s[0]"));
    assert!(wrong.fold_footprint("main", "fold").is_none());
    assert!(source_result(&wrong, &[7, 2], 1, 2, 7));
    assert!(source_result(&wrong, &[9, 2], 1, 2, 9));
    let unguarded = table(&valid.replace("{0}", "{s[0] as int}"));
    assert!(unguarded.fold_footprint("main", "fold").is_none());
    assert!(source_result(&unguarded, &[7, 2], 1, 1, 7));
    assert!(source_result(&unguarded, &[9, 2], 1, 1, 9));
}

#[test]
#[ignore = "exports regenerated source for the independent optional Lean audit"]
fn export_regenerated_frame_declarations() {
    let path = std::env::var_os("KAMOTSU_FRAME_SOURCE").expect("set the source package path");
    let output = std::env::var_os("KAMOTSU_FRAME_DEFINITIONS").expect("set the audit output path");
    let package = crate::package::load(std::path::Path::new(&path)).unwrap();
    let defs = DefinitionBodies::from_program(package.program()).unwrap();
    let actual = defs.fold_footprint("frame", "checksum").unwrap();
    assert!(actual.shifted);
    let seeded = defs.fold_footprint("frame", "continued").unwrap();
    assert!(!seeded.shifted);
    assert_eq!((seeded.list, seeded.start, seeded.end), (1, 2, 3));
    let generated = crate::prove::generate_goals(&package).unwrap();
    std::fs::write(output, generated.bundle.defs).unwrap();
}
