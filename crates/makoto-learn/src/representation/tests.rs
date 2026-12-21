use super::*;

fn fit(rows: &[Vec<u64>], widths: &[u32], f: impl Fn(&[u64]) -> u64) -> Model {
    let labels: Vec<_> = rows.iter().map(|x| f(x)).collect();
    let mut calls = 0;
    let m = learn(rows, widths, &labels, 32, |x| {
        calls += 1;
        Ok(f(x))
    })
    .unwrap();
    assert_eq!(m.queries, calls);
    m
}

#[test]
fn same_observations_support_whole_and_nonbinary_coordinates() {
    let rows: Vec<_> = (0..128).map(|i| vec![i]).collect();
    let whole = fit(&rows, &[32], |x| x[0]);
    let ternary = fit(&rows, &[32], |x| x[0] % 3);
    assert_eq!(whole.axes[0].scales, [1]);
    assert_eq!(ternary.axes[0].scales, [1, 3]);
    for x in [0, 1, 128, 10000, u32::MAX as u64] {
        assert_eq!(whole.predict(&[x]), Some(x));
        assert_eq!(ternary.predict(&[x]), Some(x % 3));
    }
}

#[test]
fn a_single_interaction_can_involve_twenty_four_fields() {
    let mut rows = vec![vec![1u64; 24]];
    for j in 0..24 {
        let mut row = rows[0].clone();
        row[j] = 0;
        rows.push(row);
    }
    let m = fit(&rows, &[1; 24], |x| x.iter().product());
    assert_eq!(m.terms.len(), 1);
    assert_eq!(m.terms[0].factors.len(), 24);
    assert_eq!(m.predict(&[0; 24]), Some(0));
    assert_eq!(m.predict(&[1; 24]), Some(1));
}

#[test]
fn many_inputs_can_change_the_same_output_position() {
    let rows: Vec<_> = (0..32)
        .map(|i| (0..24).map(|j| (i + 3 * j) % 256).collect())
        .collect();
    let m = fit(&rows, &[8; 24], |x| x.iter().sum());
    assert_eq!(m.axes.len(), 24);
    assert!(m.axes.iter().all(|a| a.scales == [1]));
    for j in 0..24 {
        let mut row = [0; 24];
        row[j] = 1;
        assert_eq!(m.predict(&row), Some(1));
    }
    assert_eq!(m.predict(&[255; 24]), Some(24 * 255));
}

#[test]
fn coefficients_can_mix_different_places_and_radices() {
    let f = |x: &[u64]| (x[0] % 3) * (x[1] / 10) + x[2];
    let rows: Vec<_> = (1..=128).map(|i| vec![i, (i * 29) % 256, i * 3]).collect();
    let m = fit(&rows, &[8, 8, 16], f);
    assert_eq!(m.axes[0].scales, [1, 3]);
    assert_eq!(m.axes[1].scales, [1, 10]);
    assert_eq!(m.axes[2].scales, [1]);
    assert_eq!(m.predict(&[200, 255, 999]), Some(1049));
}

#[test]
fn conflicting_interventions_cannot_be_published() {
    let bad = learn(&[vec![0], vec![1]], &[8], &[0, 1], 8, |_| Ok(0));
    assert!(bad.is_err());
    assert!(learn(&[vec![0], vec![2]], &[1], &[0, 1], 1, |_| Ok(0)).is_err());
}

#[test]
fn aligned_integer_terms_are_packed_only_after_fitting() {
    let mut state = 1987u64;
    let mut draw = || {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        state & 0xffff_ffff
    };
    let rows: Vec<_> = (0..1024)
        .map(|_| vec![draw(), draw(), draw() & 1])
        .collect();
    for swap in [false, true] {
        let (i, j) = if swap { (0, 1) } else { (1, 0) };
        let f = |x: &[u64]| if x[2] == 1 { x[i] & !x[j] } else { x[i] };
        let m = fit(&rows, &[32, 32, 1], f);
        assert_eq!(m.terms.len(), 64);
        let names = if swap {
            ["x".into(), "y".into(), "q".into()]
        } else {
            ["y".into(), "x".into(), "q".into()]
        };
        assert_eq!(
            m.expression(&names, &[32, 32, 1]).unwrap(),
            "if q { (x & (!y)) } else { x }"
        );
        for _ in 0..512 {
            let row = [draw(), draw(), draw() & 1];
            assert_eq!(m.predict(&row), Some(f(&row)));
        }
    }
}
