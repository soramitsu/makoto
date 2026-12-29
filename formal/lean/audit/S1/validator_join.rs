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
}
