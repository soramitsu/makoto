// Record only the validation pass at the stable loop header. Body calls
// this helper from block, while the test enters the outer statements
// directly. The original statement check still computes every state.
type NestEvent = (usize, u32, Option<Init>);
thread_local! {
    static NEST_ROWS: std::cell::RefCell<Option<Vec<NestEvent>>> = const { std::cell::RefCell::new(None) };
    static NEST_DEPTH: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

pub(super) fn nested_statement(body: &mut Body<'_, '_>, stmt: &Stmt, start: Init) -> Option<Init> {
    if body.quiet != 0 {
        return body.stmt(stmt, start);
    }
    let old = NEST_DEPTH.get();
    NEST_DEPTH.set(old + 1);
    let post = body.stmt(stmt, start);
    NEST_DEPTH.set(old);
    NEST_ROWS.with_borrow_mut(|rows| {
        if let Some(active) = rows {
            active.push((old + 1, stmt.site.0, post.clone()));
        }
    });
    post
}

#[test]
fn s1_nested_exits() {
    type Fields = (
        Vec<bool>,
        Vec<bool>,
        Vec<(Place, bool)>,
        Vec<(Place, u32)>,
        Vec<(Place, LocalId)>,
    );
    let root = std::path::PathBuf::from(std::env::var_os("MAKOTO_NESTED_INPUT").unwrap());
    let names = std::fs::read_to_string(root.join("packages")).unwrap();
    let mut observed = String::new();
    let mut counts = [0usize; 4];
    let mut seen = BTreeSet::new();
    for name in names.split_ascii_whitespace() {
        assert!(seen.insert(name));
        let bytes = std::fs::read(root.join(format!("{name}.json"))).unwrap();
        let p: Program = serde_json::from_slice(&bytes).unwrap();
        validate_partial(&p).unwrap();
        for (i, f) in p.fns.iter().enumerate() {
            let Some(code) = &f.body else { continue };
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
            let mut state = Some(Init::new(f.locals.len(), n));
            assert!(NEST_ROWS.replace(Some(Vec::new())).is_none());
            for stmt in code {
                state = b.stmt(stmt, state.unwrap());
            }
            assert!(v.diags.is_empty());
            assert!(state.is_none());
            assert_eq!(NEST_DEPTH.get(), 0);
            let mut sites = BTreeSet::new();
            counts[0] += 1;
            for (level, site, post) in NEST_ROWS.take().unwrap() {
                assert!(sites.insert(site));
                counts[level] += 1;
                let record: Option<Fields> = post.map(|s| {
                    (
                        s.whole,
                        s.maybe,
                        s.holes.into_iter().map(|h| (h.place, h.definite)).collect(),
                        s.variants,
                        s.vec_lens,
                    )
                });
                observed.push_str(&serde_json::to_string(&(name, i, level, site, record)).unwrap());
                observed.push('\n');
            }
        }
    }
    assert_eq!(seen.len(), 15);
    assert_eq!(counts, [74, 395, 93, 8]);
    std::fs::write(std::env::var_os("MAKOTO_NESTED_OBS").unwrap(), observed).unwrap();
}
