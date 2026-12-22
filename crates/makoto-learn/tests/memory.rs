//! These exercise the public memory itself with no language or code emitter.
use makoto_learn::memory::{learn, Block};

#[test]
fn arbitrary_labels_can_require_all_twelve_inputs() {
    let mut state = 99u64;
    let mut entries: Vec<u64> = (0..4096)
        .map(|_| {
            state = state.wrapping_mul(6364136223846793005).wrapping_add(1);
            state >> 32
        })
        .collect();
    // Changing any single field at zero changes the same output bit.
    entries[0] &= !1;
    for i in 0..12 {
        entries[1 << i] |= 1;
    }
    let row = |i: usize| (0..12).map(|j| ((i >> j) & 1) as u64).collect::<Vec<_>>();
    let mut rows = vec![row(0)];
    rows.extend((0..12).map(|j| row(1 << j)));
    let answer = |r: &[u64]| entries[r.iter().rev().fold(0usize, |i, &x| 2 * i + x as usize)];
    let labels: Vec<_> = rows.iter().map(|r| answer(r)).collect();
    let memory = learn(&rows, &[1; 12], &labels, 32, |r| Ok(answer(r))).unwrap();
    assert_eq!(memory.axes.len(), 12);
    assert_eq!(
        memory
            .blocks
            .iter()
            .map(|b| match b {
                Block::Table(data) => data.len(),
                _ => 0,
            })
            .sum::<usize>(),
        entries.len()
    );
    for (i, y) in entries.into_iter().enumerate() {
        assert_eq!(memory.predict(&row(i)), Some(y));
    }
}

#[test]
fn conflicting_labels_are_rejected_instead_of_published() {
    let rows = [vec![15], vec![15]];
    assert!(learn(&rows, &[8], &[15, 16], 8, |r| Ok(r[0])).is_err());
    assert!(learn(&rows, &[8], &[15, 15], 8, |_| Ok(256)).is_err());
}
