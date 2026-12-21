use super::*;

fn train(rows: &[Vec<u64>], widths: &[u32], out: u32, f: impl Fn(&[u64]) -> u64) -> Model {
    let labels: Vec<_> = rows.iter().map(|r| f(r)).collect();
    let mut calls = 0;
    let m = learn(rows, widths, &labels, out, |r| {
        calls += 1;
        Ok(f(r))
    })
    .unwrap();
    assert_eq!(m.queries, calls);
    for (row, y) in rows.iter().zip(labels) {
        assert_eq!(m.predict(row), Some(y));
    }
    m
}

#[test]
fn accepts_an_irregular_non_positional_cut() {
    let rows = [vec![0], vec![99_999_999]];
    let m = train(&rows, &[32], 32, |r| if r[0] < 1_000_003 { 0 } else { 901 });
    assert!(matches!(
        m.blocks[m.root],
        Block::Split { cut: 1_000_003, .. }
    ));
    assert_eq!(m.predict(&[1_000_002]), Some(0));
    assert_eq!(m.predict(&[1_000_003]), Some(901));
    assert!(pack::expression(&m, &["x".into()]).is_none());
}

#[test]
fn arbitrary_memory_including_unseen_entries() {
    let rows = [vec![1], vec![9]];
    let f = |r: &[u64]| (r[0] * r[0] + 109 * r[0] + 67) % 251;
    let m = train(&rows, &[8], 32, f);
    assert!(matches!(&m.blocks[m.root],Block::Table(v) if v.len()==256));
    for x in 0..=255 {
        assert_eq!(m.predict(&[x]), Some(f(&[x])));
    }
    assert_eq!(m.predict(&[256]), None);
}

#[test]
fn identical_endpoints_do_not_justify_word_packing() {
    let rows = [vec![0], vec![255]];
    let f = |r: &[u64]| if r[0] == 197 { 4 } else { r[0] };
    let m = train(&rows, &[8], 8, f);
    assert_eq!(m.predict(&[197]), Some(4));
    assert!(pack::expression(&m, &["x".into()]).is_none());
    assert!(m.expression(&["x".into()]).unwrap().starts_with('['));
}

#[test]
fn translated_blocks_can_recover_a_guarded_mask_in_both_orders() {
    let mut state = 8716u64;
    let mut draw = || {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        state & 0xffff_ffff
    };
    let rows: Vec<_> = (0..256)
        .map(|_| vec![draw(), draw(), draw(), draw() & 1])
        .collect();
    for (a, b) in [(0, 2), (2, 0)] {
        let f = |r: &[u64]| if r[3] != 0 { r[a] & !r[b] } else { r[a] };
        let m = train(&rows, &[32, 32, 32, 1], 32, f);
        assert_eq!(m.axes.len(), 3);
        assert!(m.reused > 0);
        for _ in 0..1024 {
            let r = [draw(), draw(), draw(), draw() & 1];
            assert_eq!(m.predict(&r), Some(f(&r)));
        }
        let mut names = vec!["x".to_string(); 4];
        names[a] = "a".into();
        names[b] = "b".into();
        names[3] = "c".into();
        assert_eq!(
            m.expression(&names).unwrap(),
            "if c { (a & (!b)) } else { a }"
        );
    }
}
