//! Compare fits with formulas evaluated independently of [`Formula`].

use super::*;
use num_traits::Signed;

fn big(n: i64) -> BigInt {
    BigInt::from(n)
}

fn pow2(bits: u64) -> BigInt {
    BigInt::one() << bits
}

fn near(bits: u64, offset: i64) -> BigInt {
    pow2(bits) + offset
}

fn abs(n: BigInt) -> BigInt {
    n.abs()
}

fn open(arity: usize) -> Vec<Axis> {
    vec![
        Axis {
            min: None,
            max: None
        };
        arity
    ]
}

fn config(max_error: impl Into<BigInt>) -> Config {
    Config {
        max_error: max_error.into(),
        family: Family::Auto,
        accurate: false,
        range: Range::default(),
    }
}

fn draw(axes: &[Axis], bits: u64, seed: u64, n: usize) -> Vec<Vec<BigInt>> {
    let mut sampler = Sampler::new(axes, &[], bits, seed);
    let mut rows = std::collections::BTreeSet::new();
    rows.extend(sampler.corners());
    while rows.len() < n {
        rows.insert(sampler.row());
    }
    rows.into_iter().collect()
}

type Teacher = dyn Fn(&[BigInt]) -> BigInt;

fn labels(rows: &[Vec<BigInt>], f: &Teacher) -> Vec<BigInt> {
    rows.iter().map(|x| f(x)).collect()
}

fn best(rows: &[Vec<BigInt>], f: &Teacher, config: &Config) -> Candidate {
    let found = search(rows, &labels(rows, f), config).unwrap();
    found.candidates.into_iter().next().unwrap()
}

/// Fit on one stream and compare on another, one value at a time.
fn learns(arity: usize, bits: u64, family: Family, f: &Teacher) -> Model {
    let axes = open(arity);
    let winner = best(&draw(&axes, bits, 1, 160), f, &config(0));
    assert_eq!(winner.score.max_error, big(0), "{:?}", winner.family);
    assert_eq!(winner.family, family);
    for x in draw(&axes, bits, 2, 200) {
        assert_eq!(winner.model.predict(&x), f(&x), "at {x:?}");
    }
    winner.model
}

#[test]
fn affine_coefficients_are_exact_at_every_magnitude() {
    for bits in [128, 256, 512, 1024, 4096, 16384] {
        let (a, b) = (near(bits, 17), near(bits + 3, -3));
        for (s, t) in [(1, 1), (-1, 1), (1, -1), (-1, -1)] {
            let (a, b): (BigInt, BigInt) = (&a * s, &b * t);
            let (c, d) = (a.clone(), b.clone());
            let m = learns(1, 256, Family::Affine, &move |x| &c * &x[0] + &d);
            assert_eq!(
                m,
                Model::Leaf(Formula {
                    terms: vec![(vec![1], a)],
                    constant: b,
                    divisor: big(1)
                })
            );
        }
    }
}

#[test]
fn a_float_sized_perturbation_changes_the_model() {
    // These teachers agree in the leading 4000 bits of every answer.
    let huge = pow2(4096);
    let models: Vec<Model> = [-1, 0, 1]
        .into_iter()
        .map(|k| {
            let c: BigInt = &huge + k;
            learns(1, 64, Family::Constant, &move |_| c.clone())
        })
        .collect();
    assert_ne!(models[0], models[1]);
    assert_ne!(models[1], models[2]);
}

#[test]
fn polynomials_include_cross_terms_and_large_centers() {
    let c = near(200, 9);
    let k = c.clone();
    let m = learns(1, 512, Family::Polynomial, &move |x| {
        let d = &x[0] - &k;
        &d * &d + 5
    });
    assert_eq!(m.leaves()[0].terms[0], (vec![1], &c * -2));
    let k = near(900, 1);
    let m = learns(2, 300, Family::Polynomial, &move |x| {
        &k * &x[0] * &x[1] - &x[1] * 3 + &k
    });
    assert_eq!(m.leaves()[0].degree(), 2);
    learns(1, 300, Family::Polynomial, &|x| {
        x[0].pow(6) - x[0].pow(3) * 4 + 1
    });
}

#[test]
fn half_integers_and_quotients_keep_an_exact_divisor() {
    // The numerator is always even, so the division is exact.
    let m = learns(1, 400, Family::Polynomial, &|x| {
        &x[0] * (&x[0] + 1) / 2 + pow2(700)
    });
    assert_eq!(m.leaves()[0].divisor, big(2));
    let m = learns(1, 600, Family::Affine, &|x| &x[0] / 3);
    assert_eq!(
        m,
        Model::Leaf(Formula {
            terms: vec![(vec![1], big(1))],
            constant: big(0),
            divisor: big(3)
        })
    );
    let d = pow2(300);
    let k = d.clone();
    let m = learns(2, 900, Family::Affine, &move |x| (&x[0] * 5 - &x[1]) / &k);
    assert_eq!(m.leaves()[0].divisor, d);
}

#[test]
fn continuous_pieces_meet_exactly_without_nearby_observations() {
    for bits in [128, 512, 4096] {
        let (c, d) = (near(bits, 12345), near(bits / 2, -1));
        let k = c.clone();
        let axes = open(1);
        // Ten bits of margin put observations on both sides of the corner.
        let rows = draw(&axes, bits + 10, 3, 200);
        let f = move |x: &[BigInt]| abs(&x[0] - &k) + &d;
        let winner = best(&rows, &f, &config(0));
        assert_eq!(winner.family, Family::Piecewise);
        let Model::Split { cut, .. } = &winner.model else {
            panic!("{winner:?}");
        };
        assert_eq!(cut.weights, [big(1)]);
        assert!(cut.limit == c || cut.limit == &c + 1, "{}", cut.limit);
        for offset in -3..=3 {
            let x = [&c + offset];
            assert_eq!(winner.model.predict(&x), f(&x));
        }
    }
}

#[test]
fn oblique_and_crossing_boundaries_are_found_in_two_dimensions() {
    let c = pow2(150);
    let k = c.clone();
    let sources: [Box<Teacher>; 3] = [
        Box::new(|x| abs(&x[0] * 3 - &x[1] * 7 + 5)),
        Box::new(|x| (&x[0]).max(&x[1]).clone()),
        Box::new(move |x| abs(&x[0] - &k) + abs(&x[1] + &k)),
    ];
    for f in &sources {
        let axes = open(2);
        let anchors = [c.clone(), -&c];
        let mut sampler = Sampler::new(&axes, &anchors, 200, 5);
        let mut rows = std::collections::BTreeSet::new();
        while rows.len() < 60 * 5 {
            rows.extend(stencil(&axes, &sampler.row()));
        }
        let rows: Vec<_> = rows.into_iter().collect();
        let winner = best(&rows, f, &config(0));
        assert_eq!(winner.score.max_error, big(0));
        let mut fresh = Sampler::new(&axes, &anchors, 200, 6);
        let misses = (0..300)
            .map(|_| fresh.row())
            .filter(|x| winner.model.predict(x) != f(x))
            .count();
        assert_eq!(misses, 0, "{:?}", winner.model);
    }
}

#[test]
fn bisection_finds_a_jump_that_no_formula_predicts() {
    let c = near(500, 98765);
    let jump = |x: &[BigInt]| {
        if x[0] < c {
            &x[0] * 2
        } else {
            &x[0] * 2 + pow2(80)
        }
    };
    let axes = open(1);
    let mut rows = draw(&axes, 520, 1, 120);
    let mut y: Vec<BigInt> = rows.iter().map(|x| jump(x)).collect();
    let first = search(&rows, &y, &config(0)).unwrap().candidates.remove(0);
    assert_eq!(first.score.max_error, big(0));
    let range = Range::default();
    let zero = big(0);
    let mut calls = 0;
    let more = refine(&first.model, &rows, &range, &zero, 2000, |x| {
        calls += 1;
        Ok(Some(jump(x)))
    })
    .unwrap();
    assert_eq!(calls, more.queries);
    assert!(calls < 530, "{calls}");
    assert!(!more.exhausted);
    for (x, y) in more.rows.iter().zip(&more.labels) {
        assert_eq!(jump(x), *y);
    }
    rows.extend(more.rows);
    y.extend(more.labels);
    let last = search(&rows, &y, &config(0)).unwrap().candidates.remove(0);
    let Model::Split { cut, .. } = &last.model else {
        panic!()
    };
    assert_eq!(cut.limit, c);
    assert_eq!(cut.gap, (&c - 1, c.clone()));

    let short = refine(&first.model, &rows[..120], &range, &zero, 10, |x| {
        Ok(Some(jump(x)))
    })
    .unwrap();
    assert!(short.exhausted);
    assert_eq!(short.queries, 10);
}

// Every line through two residual signs is a vertex. Trying all triples of
// observations is a slow but independent way to find the best real line.
fn brute_force(points: &[(i64, i64)]) -> (BigInt, BigInt) {
    let mut worst = (big(0), big(1));
    for (i, a) in points.iter().enumerate() {
        for (j, b) in points.iter().enumerate().skip(i + 1) {
            for c in &points[j + 1..] {
                let mut p = [*a, *b, *c];
                p.sort_unstable();
                let [a, b, c] = p;
                if a.0 == c.0 {
                    continue;
                }
                // Vertical distance from the middle point to the outer chord.
                let n = ((c.0 - a.0) * (b.1 - a.1) - (c.1 - a.1) * (b.0 - a.0)).abs();
                let d = 2 * (c.0 - a.0);
                if big(n) * &worst.1 > &worst.0 * d {
                    worst = (big(n), big(d));
                }
            }
        }
    }
    worst
}

#[test]
fn minimax_level_matches_exhaustive_search() {
    let mut state = 7u64;
    let mut word = || {
        state = state
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        (state >> 33) as i64
    };
    for _ in 0..60 {
        let mut points = std::collections::BTreeMap::new();
        while points.len() < 9 {
            points.insert(word() % 50 - 25, word() % 100 - 50);
        }
        let points: Vec<(i64, i64)> = points.into_iter().collect();
        let rows: Vec<_> = points.iter().map(|p| vec![big(1), big(p.0)]).collect();
        let y: Vec<_> = points.iter().map(|p| big(p.1)).collect();
        let fit = minimax::fit(&rows, &y, &[0, 1]).unwrap();
        let (n, d) = brute_force(&points);
        assert_eq!(&fit.level * &d, n * &fit.divisor, "{points:?}");
        for (x, y) in rows.iter().zip(&y) {
            let r = abs(y * &fit.divisor - dot(&fit.coefficients, x));
            assert!(r <= fit.level);
        }
    }
}

#[test]
fn noise_leaves_the_smallest_reachable_error_and_short_constants() {
    let slope = near(400, 3);
    let rows: Vec<Vec<BigInt>> = (0..60).map(|i| vec![pow2(100) + i * i]).collect();
    // Alternating noise of size 7 on an exact line. No line does better.
    let y: Vec<BigInt> = rows
        .iter()
        .enumerate()
        .map(|(i, x)| &slope * &x[0] + if i % 2 == 0 { 7 } else { -7 })
        .collect();
    let mut c = config(7);
    c.family = Family::Affine;
    let found = search(&rows, &y, &c).unwrap();
    let winner = &found.candidates[0];
    assert_eq!(winner.score.max_error, big(7));
    assert_eq!(winner.model.leaves()[0].terms, [(vec![1], slope)]);
    c.max_error = big(5);
    let found = search(&rows, &y, &c).unwrap();
    assert!(found.candidates[0].score.max_error >= big(7));
    assert!(found.candidates[0].score.max_error <= big(8));

    // A generous budget pays for shorter coefficients.
    let exact = |x: &[BigInt]| &x[0] * (pow2(300) + 1) + pow2(600) + 1;
    let rows: Vec<Vec<BigInt>> = (0..40).map(|i| vec![big(i * 1000)]).collect();
    let tight = best(&rows, &exact, &config(0));
    let loose = best(&rows, &exact, &config(pow2(20)));
    assert!(loose.score.max_error <= pow2(20));
    assert!(loose.size < tight.size);
    let accurate = Config {
        accurate: true,
        ..config(pow2(20))
    };
    assert_eq!(best(&rows, &exact, &accurate).score.max_error, big(0));
}

#[test]
fn smooth_curves_use_pieces_within_a_budget() {
    let rows: Vec<Vec<BigInt>> = (0..200).map(|i| vec![pow2(200) + i]).collect();
    let bowl = |x: &[BigInt]| {
        let d: BigInt = &x[0] - pow2(200) - 100;
        d.pow(4)
    };
    let mut c = config(200_000);
    c.family = Family::Piecewise;
    let winner = best(&rows, &bowl, &c);
    assert!(winner.score.max_error <= big(200_000));
    assert!(winner.model.leaves().len() < 20);
}

#[test]
fn scores_count_clamped_predictions() {
    let range = Range {
        min: Some(big(0)),
        max: Some(big(255)),
    };
    let model = Model::Leaf(Formula {
        terms: vec![(vec![1], big(1))],
        constant: big(0),
        divisor: big(1),
    });
    let rows = vec![vec![-pow2(300)], vec![big(9)], vec![pow2(300)]];
    let s = score(&model, &range, &rows, &[big(0), big(12), big(254)]);
    assert_eq!((s.exact, s.max_error, s.total_error), (1, big(3), big(4)));
}

#[test]
fn a_table_reproduces_unrelated_rows_and_is_never_automatic() {
    let rows: Vec<Vec<BigInt>> = (0..20)
        .map(|i| vec![pow2(10 * i), big(i as i64 % 3)])
        .collect();
    let y: Vec<BigInt> = (0..20u64)
        .map(|i| big((i * i * 7919 % 101) as i64))
        .collect();
    let auto = search(&rows, &y, &config(0)).unwrap();
    assert!(auto.candidates.iter().all(|c| c.family != Family::Table));
    assert!(auto.candidates[0].score.max_error > big(0));
    let mut c = config(0);
    c.family = Family::Table;
    let table = search(&rows, &y, &c).unwrap().candidates.remove(0);
    assert_eq!(table.score.exact, 20);
}

#[test]
fn simplest_rationals_match_a_scan_of_denominators() {
    for d in 1..30i64 {
        for a in -40..40i64 {
            for w in 0..6i64 {
                let (n, q) = algebra::simplest((big(a), big(d)), (big(a + w), big(d)));
                let expected = (1..=d)
                    .find(|&q| {
                        (a * q).div_euclid(d) * d == a * q || {
                            let first = (a * q + d - 1).div_euclid(d);
                            first * d <= (a + w) * q
                        }
                    })
                    .unwrap();
                assert_eq!(q, big(expected), "{a}/{d} + {w}/{d}");
                assert!(&n * d >= big(a) * &q && &n * d <= big(a + w) * &q);
            }
        }
    }
}

#[test]
fn malformed_observations_are_errors() {
    let c = config(0);
    assert!(search(&[], &[], &c).is_err());
    assert!(search(&[vec![]], &[big(1)], &c).is_err());
    assert!(search(&[vec![big(1)]], &[], &c).is_err());
    assert!(search(&[vec![big(1)], vec![big(1), big(2)]], &[big(1), big(2)], &c).is_err());
    assert!(search(&[vec![big(1)]], &[big(1)], &config(-1)).is_err());
    let mut narrow = config(0);
    narrow.range.max = Some(big(5));
    assert!(search(&[vec![big(1)]], &[big(6)], &narrow).is_err());
}

#[test]
fn samples_respect_open_and_closed_ends() {
    let axes = [
        Axis {
            min: Some(big(0)),
            max: None,
        },
        Axis {
            min: Some(big(-3)),
            max: Some(big(4)),
        },
        Axis {
            min: None,
            max: Some(-pow2(300)),
        },
    ];
    let rows = draw(&axes, 700, 9, 400);
    assert_eq!(rows, draw(&axes, 700, 9, 400));
    for x in &rows {
        assert!(axes.iter().zip(x).all(|(a, n)| a.contains(n)));
    }
    assert!(rows.iter().any(|x| x[0].bits() > 512));
    assert!(rows.iter().filter(|x| x[0].bits() < 8).count() > 20);
    assert_eq!(axes[1].len(), Some(big(8)));
    assert_eq!(axes[0].len(), None);
}
