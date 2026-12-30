// Extra test appended to the temporary validator's existing test module.
// The Init fields and join function are private to validate.rs.
#[test]
fn s1_join_rows() {
    type Row = (
        Vec<bool>,
        Vec<bool>,
        Vec<(Place, bool)>,
        Vec<(Place, u32)>,
        Vec<(Place, LocalId)>,
    );
    let text = std::fs::read_to_string(std::env::var_os("MAKOTO_JOIN_ROWS").unwrap()).unwrap();
    let mut rows = text.lines().map(|line| {
        serde_json::from_str::<Option<Row>>(line).unwrap().map(
            |(whole, maybe, gaps, variants, vec_lens)| Init {
                whole,
                maybe,
                holes: gaps
                    .into_iter()
                    .map(|(place, definite)| Hole { place, definite })
                    .collect(),
                variants,
                vec_lens,
            },
        )
    });
    let states: Vec<_> = rows.by_ref().take(65).collect();
    assert_eq!(states.len(), 65);
    assert!(states[0].is_none());
    for (i, left) in states.iter().enumerate() {
        assert!(!states[..i].contains(left));
        for (j, right) in states.iter().enumerate() {
            let actual = join(left.clone(), right.clone());
            assert_eq!(actual, rows.next().unwrap(), "join mismatch at {i}/{j}");
        }
    }
    assert!(rows.next().is_none());
    println!("Checked 4225 Rust joins on 65 optional states.");
    s1_branch_rows();
    s1_windows_rows();
}

// Exercise the operand and both arms on the emitted Core, then the real
// If statement dispatch and the validator's verdict for the whole body.
fn s1_branch_rows() {
    type Exit = Option<(Vec<bool>, Vec<bool>)>;
    fn expected(exit: Exit) -> Option<Init> {
        exit.map(|(whole, maybe)| Init {
            whole,
            maybe,
            ..Init::default()
        })
    }

    let text = std::fs::read_to_string(std::env::var_os("MAKOTO_BRANCH_ROWS").unwrap()).unwrap();
    let mut seen = BTreeSet::new();
    let mut accepted = 0;
    let mut uninitialized = 0;
    for (i, line) in text.lines().enumerate() {
        let (p, yes, no, both, verdict): (Program, Exit, Exit, Exit, bool) =
            serde_json::from_str(line).unwrap();
        assert!(seen.insert(serde_json::to_string(&p).unwrap()));
        assert_eq!(p.fns.len(), 6);
        let f = &p.fns[5];
        let code = f.body.as_ref().unwrap();
        let first = &code[0];
        let StmtKind::If {
            cond,
            then_block,
            else_block,
        } = &first.kind
        else {
            panic!("missing branch at {i}");
        };
        let reaches_return = both.is_some() && code.len() > 1;
        let inits = prescan(code, f.locals.len());
        let n = f.params.len();
        let start = Init::new(f.locals.len(), n);
        let mut v = V::new(&p);
        let modes = (0..f.locals.len())
            .map(|j| f.params.get(j).map(|param| param.mode))
            .collect();
        let mut b = Body::new(
            &mut v,
            "choose",
            &f.locals,
            n,
            modes,
            Some((FnId(5), f, &inits)),
            BTreeSet::new(),
        );
        b.check_init_sites();
        let mut state = start.clone();
        assert_eq!(b.operand(first, cond, &mut state), Some(Ty::Bool));
        assert_eq!(
            b.block(then_block, state.clone()),
            expected(yes),
            "join mismatch at branch {i}/yes"
        );
        assert_eq!(
            b.block(else_block, state),
            expected(no),
            "join mismatch at branch {i}/no"
        );
        assert_eq!(
            b.stmt(first, start),
            expected(both),
            "join mismatch at branch {i}/joined"
        );
        assert!(
            v.diags.is_empty(),
            "unexpected arm errors {i}: {:?}",
            v.diags
        );

        let result = validate_partial(&p);
        assert_eq!(
            result.is_ok(),
            verdict,
            "join mismatch at branch {i}/verdict: {result:?}"
        );
        if let Err(errors) = result {
            let reason = if reaches_return { E_INIT } else { E_EXITS };
            assert_eq!(
                errors.len(),
                1,
                "unexpected errors at branch {i}: {errors:?}"
            );
            assert_eq!(errors[0].code, reason, "wrong refusal at branch {i}");
            uninitialized += usize::from(reaches_return);
        }
        accepted += usize::from(verdict);
    }
    assert_eq!((seen.len(), accepted, uninitialized), (48, 21, 7));
    println!("Checked 48 Rust If traces and function verdicts (21 accepted, 27 refused).");

    let text = std::fs::read_to_string(std::env::var_os("MAKOTO_NESTED_ROWS").unwrap()).unwrap();
    let reasons = [
        None,
        Some(E_STRUCTURE),
        Some(E_LOOP_DEPTH),
        Some(E_PATTERNS),
        Some(E_LOOP_DEPTH),
        Some(E_STRUCTURE),
    ];
    assert_eq!(text.lines().count(), reasons.len());
    let mut seen = BTreeSet::new();
    for (i, (line, reason)) in text.lines().zip(reasons).enumerate() {
        let (p, verdict): (Program, bool) = serde_json::from_str(line).unwrap();
        assert!(seen.insert(serde_json::to_string(&p).unwrap()));
        let result = validate_partial(&p);
        assert_eq!(
            result.is_ok(),
            verdict,
            "join mismatch at nested {i}/verdict: {result:?}"
        );
        match reason {
            None => result.unwrap(),
            Some(code) => {
                let errors = result.unwrap_err();
                assert!(!errors.is_empty());
                assert!(
                    errors.iter().all(|e| e.code == code),
                    "nested {i}: {errors:?}"
                );
            }
        }
    }
    println!("Checked 6 Rust nested verdicts (1 accepted, 5 refused).");
}

// Recompute every outer transfer on the original package, with no
// expected fields supplied to Body. The three excluded Echo bodies
// use shared and task handles outside the Lean call fragment.
fn s1_windows_rows() {
    type Fields = (
        Vec<bool>,
        Vec<bool>,
        Vec<(Place, bool)>,
        Vec<(Place, u32)>,
        Vec<(Place, LocalId)>,
    );
    let input = std::path::PathBuf::from(std::env::var_os("MAKOTO_WINDOWS_DIR").unwrap());
    let data = std::fs::read_to_string(std::env::var_os("MAKOTO_WINDOWS_ROWS").unwrap()).unwrap();
    let mut rows = data.lines();
    let names = std::fs::read_to_string(input.join("packages")).unwrap();
    let mut packages = BTreeSet::new();
    let mut slots = 0usize;
    let mut exits = 0usize;
    for name in names.split_ascii_whitespace() {
        assert!(packages.insert(name));
        let bytes = std::fs::read(input.join(format!("{name}.json"))).unwrap();
        let p: Program = serde_json::from_slice(&bytes).unwrap();
        validate_partial(&p).unwrap();
        for (i, f) in p.fns.iter().enumerate() {
            let Some(code) = &f.body else { continue };
            if name == "echo" && [7, 10, 14].contains(&i) {
                continue;
            }
            let inits = prescan(code, f.locals.len());
            let n = f.params.len();
            let mut v = V::new(&p);
            let modes = (0..f.locals.len())
                .map(|j| f.params.get(j).map(|param| param.mode))
                .collect();
            let mut b = Body::new(
                &mut v,
                name,
                &f.locals,
                n,
                modes,
                Some((FnId(i as u32), f, &inits)),
                BTreeSet::new(),
            );
            b.check_init_sites();
            let mut compare = |position: usize, state: &Option<Init>| {
                let row = rows.next().expect("join mismatch at windows length");
                let (package, slot, j, fields): (String, usize, usize, Option<Fields>) =
                    serde_json::from_str(row).unwrap();
                assert_eq!(
                    (package.as_str(), slot, j),
                    (name, i, position),
                    "join mismatch at windows identity"
                );
                let expected = fields.map(|(whole, maybe, gaps, variants, vec_lens)| Init {
                    whole,
                    maybe,
                    holes: gaps
                        .into_iter()
                        .map(|(place, definite)| Hole { place, definite })
                        .collect(),
                    variants,
                    vec_lens,
                });
                assert_eq!(
                    *state, expected,
                    "join mismatch at windows {name}/{i}/{position}"
                );
            };
            let mut state = Some(Init::new(f.locals.len(), n));
            compare(0, &state);
            slots += 1;
            for (j, stmt) in code.iter().enumerate() {
                state = b.stmt(stmt, state.unwrap());
                compare(j + 1, &state);
                exits += 1;
            }
            assert!(v.diags.is_empty(), "{name} #{i}: {:?}", v.diags);
            assert!(state.is_none());
        }
    }
    assert!(rows.next().is_none());
    assert_eq!((packages.len(), slots, exits), (15, 71, 764));
    println!("Checked 71 Windows starts and 764 statement exits in 15 Rust programs.");
}
