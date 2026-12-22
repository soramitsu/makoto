use super::*;

#[test]
fn all_three_input_functions_replay_without_a_gate_catalogue() {
    let rows: Vec<_> = (0..8).map(|x| vec![x]).collect();
    for code in 0..256u64 {
        let answers: Vec<_> = (0..8).map(|x| (code >> x) & 1).collect();
        let g = learn(&rows, &[8], &answers, 8).unwrap();
        for (row, y) in rows.iter().zip(answers) {
            assert_eq!(g.predict(row), Some(y));
        }
    }
}

#[test]
fn wiring_depth_and_map_arity_follow_the_labels() {
    let rows: Vec<_> = (0..16u64).map(|v| vec![v]).collect();
    let fit = |f: fn(u64) -> u64| {
        let y: Vec<_> = rows.iter().map(|row| f(row[0])).collect();
        learn(&rows, &[8], &y, 8).unwrap()
    };
    let wires = fit(|x| ((x >> 3) & 1) | ((x & 1) << 6));
    assert_eq!(wires.depth(), 0);
    assert!(wires.nodes().is_empty());
    let expr = wires.expression(&["x".into()], &[8]).unwrap();
    assert!(expr.contains("x & 8") && expr.contains("64u8"));
    let majority = fit(|x| u64::from((x & 7).count_ones() >= 2));
    assert_eq!(majority.depth(), 1);
    assert_eq!(majority.nodes()[0].pins.len(), 3);
    // The two output bits depend on the same hidden signal. It should
    // have one producer, even though its two consumers use different pins.
    let shared = fit(|x| {
        let h = u64::from(x & 3 == 3);
        (h & (x >> 2)) | ((h & (x >> 3)) << 5)
    });
    assert_eq!(shared.depth(), 2);
    assert_eq!(shared.nodes().len(), 3);
    assert_eq!(shared.tables().len(), 1);
    assert_eq!(
        shared
            .nodes()
            .iter()
            .filter(|n| n.pins.contains(&Wire::Node(0)))
            .count(),
        2
    );
}

#[test]
fn aligned_parity_emits_word_xor() {
    let rows: Vec<_> = (0..=255)
        .flat_map(|x| (0..8).map(move |bit| vec![x, 1 << bit]))
        .collect();
    let y: Vec<_> = rows.iter().map(|x| x[0] ^ x[1]).collect();
    let graph = learn(&rows, &[8, 8], &y, 8).unwrap();
    assert_eq!(
        graph
            .expression(&["a".into(), "b".into()], &[8, 8])
            .unwrap(),
        "(a ^ b)"
    );
}

#[test]
fn packed_lowering_uses_observed_alignment() {
    let mut state = 9857u64;
    let mut draw = || {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        state & 255
    };
    let rows: Vec<_> = (0..512u64).map(|i| vec![draw(), draw(), i & 1]).collect();
    let y: Vec<_> = rows
        .iter()
        .map(|x| if x[2] == 1 { x[1] & !x[0] } else { x[1] })
        .collect();
    let g = learn(&rows, &[8, 8, 1], &y, 8).unwrap();
    assert_eq!(g.depth(), 2);
    assert_eq!(g.tables().len(), 2);
    assert_eq!(g.nodes().len(), 16);
    assert_eq!(
        g.expression(&["a".into(), "b".into(), "f".into()], &[8, 8, 1])
            .unwrap(),
        "if f { (b & (!a)) } else { b }"
    );
}
