// Observe the original validator without supplying the Lean states.
#[test]
fn s1_echo_slots() {
    type Fields = (
        Vec<bool>,
        Vec<bool>,
        Vec<(Place, bool)>,
        Vec<(Place, u32)>,
        Vec<(Place, LocalId)>,
    );
    let input = std::path::PathBuf::from(std::env::var_os("MAKOTO_SERVICE_INPUT").unwrap());
    let name = "echo";
    let bytes = std::fs::read(input).unwrap();
    let mut observed = String::new();
    let mut counts = Vec::new();
    let p: Program = serde_json::from_slice(&bytes).unwrap();
    validate_partial(&p).unwrap();
    for (i, f) in p.fns.iter().enumerate() {
        let Some(code) = &f.body else { continue };
        if ![7, 10, 14].contains(&i) {
            continue;
        }
        counts.push((i, code.len() + 1));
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
            let record: Option<Fields> = state.as_ref().map(|s| {
                (
                    s.whole.clone(),
                    s.maybe.clone(),
                    s.holes
                        .iter()
                        .map(|h| (h.place.clone(), h.definite))
                        .collect(),
                    s.variants.clone(),
                    s.vec_lens.clone(),
                )
            });
            observed.push_str(&serde_json::to_string(&(name, i, position, record)).unwrap());
            observed.push('\n');
        };
        let mut state = Some(Init::new(f.locals.len(), n));
        compare(0, &state);
        for (j, stmt) in code.iter().enumerate() {
            state = b.stmt(stmt, state.unwrap());
            compare(j + 1, &state);
        }
        assert!(v.diags.is_empty());
        assert!(state.is_none());
    }
    assert_eq!(counts, vec![(7, 14), (10, 29), (14, 3)]);
    std::fs::write(std::env::var_os("MAKOTO_SERVICE_ROWS").unwrap(), observed).unwrap();
}
