use super::*;
use Feature::{Channel, Constant, Context as Enc};
use Test::{AtLeast, Bit, Byte};

fn graph(x: u8) -> Graph {
    Graph {
        nodes: vec![vec![x]],
        edges: vec![[0, 0]],
        edge_features: vec![],
        root: 0,
    }
}
fn leaf(x: u8, y: u8) -> Node {
    Node {
        payload: vec![x.into(), y.into()],
        children: vec![None, None],
    }
}
fn count(x: u8, y: u8) -> usize {
    if x == 0 {
        0
    } else {
        (257 + usize::from(x)).min(300 + usize::from(y))
    }
}
fn tests() -> Vec<Test> {
    vec![
        Byte(predicate::Test::Eq(Channel(0), Constant(0))),
        AtLeast {
            base: Some(Enc(0)),
            offset: 257,
        },
        AtLeast {
            base: Some(Enc(1)),
            offset: 300,
        },
    ]
}
fn model() -> GraphModel {
    let cases = [
        (0, 600),
        (1, 257),
        (1, 258),
        (1, 259),
        (7, 0),
        (7, 1),
        (7, 265),
        (255, 513),
        (40, 900),
    ];
    let inputs = cases.map(|(x, _)| graph(x));
    let limits = cases.map(|(_, n)| n);
    let labels = cases.map(|(x, n)| vec![vec![x]; count(x, 255).min(n)]);
    fit_graph(&inputs, &labels, 1, 0, 1, 1, 1, Some(&limits))
        .unwrap()
        .remove(0)
}

#[test]
fn graph_learns_the_full_position_from_censored_and_complete_sequences() {
    let model = model();
    assert_eq!(model.function.any_of().unwrap(), tests()[..2]);
    for x in 0..=255 {
        for cap in [0, 1, 256, 257, 281, usize::MAX] {
            let g = graph(x);
            let expected = vec![x; count(x, 255).min(cap)];
            assert_eq!(model.predict_flat(&g, Some(cap)).unwrap(), expected);
            let mut rows = model.stream(&g, Some(cap)).unwrap();
            let actual: Vec<_> = rows.by_ref().map(|r| r.as_ref()[0]).collect();
            assert_eq!(actual, expected);
            assert_eq!(rows.next(), None);
        }
    }
    let mut g = graph(95);
    g.edges.push([0, 0]);
    assert_eq!(model.predict_flat(&g, None).unwrap(), vec![190; 447]);
}

#[test]
fn tree_learns_two_independent_full_position_tests() {
    let cases = [
        (0, 0),
        (0, 12),
        (1, 0),
        (7, 99),
        (40, 16),
        (90, 0),
        (90, 1),
        (190, 8),
        (255, 255),
        (255, 100),
    ];
    let nodes = cases.map(|(a, b)| leaf(a, b));
    let labels = cases.map(|(a, b)| vec![vec![a, b]; count(a, b)]);
    let roots: Vec<_> = (0..nodes.len()).collect();
    let model = fit_tree(&nodes, &roots, &labels, 2, 2, None)
        .unwrap()
        .remove(0);
    assert_eq!(model.function.any_of(), Some(tests()));
    for x in [0, 2, 127, 247, 255] {
        for y in 0..=255 {
            assert_eq!(
                model.predict_flat(&[leaf(x, y)], None).unwrap(),
                [x, y].repeat(count(x, y))
            );
        }
    }
    let mut parent = leaf(40, 1);
    parent.children[0] = Some(0);
    let forest = [leaf(165, 25), parent, leaf(242, 201)];
    let ys = model
        .predict_forest_flat(&forest, &[1, 2], Some(&[usize::MAX, 12]))
        .unwrap();
    assert_eq!(ys, [[205, 26].repeat(326), [242, 201].repeat(12)]);
    assert_eq!(
        model.predict_forest_flat(&forest, &[1, 2], Some(&[42])),
        None
    );
}

#[test]
fn full_index_bit_equality_and_context_parity() {
    let mut ds: Vec<_> = (0..2048)
        .map(|index| Decision {
            row: &[0],
            context: &[],
            index,
            stop: index & 512 != 0,
        })
        .collect();
    assert_eq!(Function::fit(&ds).unwrap().any_of(), Some(vec![Bit(9)]));
    for d in &mut ds {
        d.stop = d.index == 769;
    }
    assert_eq!(
        Function::fit(&ds).unwrap().any_of(),
        Some(vec![Test::At(769)])
    );
    let bytes: [[u8; 1]; 16] = std::array::from_fn(|i| [i as u8]);
    let mut parity = Vec::new();
    for context in &bytes {
        for index in [0, 1, 511, 512, 513, 1024, usize::MAX] {
            parity.push(Decision {
                row: &[4],
                context,
                index,
                stop: (context[0] & 1 != 0) ^ (index & 512 != 0),
            });
        }
    }
    let p = Function::fit(&parity).unwrap();
    assert!(!matches!(p, Function::Table(_)));
    for d in parity {
        assert_eq!(p.evaluate(d.row, d.context, d.index), Some(d.stop));
    }
}

#[test]
fn arbitrary_finite_classifier_preserves_all_bytes_and_position() {
    let mut ds: Vec<_> = (0..2048usize)
        .map(|index| Decision {
            row: &[0, 0, 0, 0, 0, 0, 0, 0],
            context: &[0, 0, 0, 0],
            index,
            stop: index.count_ones() % 2 != 0,
        })
        .collect();
    ds.extend([
        Decision {
            index: 0,
            row: &[0, 0, 0, 0, 0, 0, 0, 1],
            stop: true,
            ..ds[0]
        },
        Decision {
            index: 0,
            context: &[0, 0, 0, 1],
            stop: true,
            ..ds[0]
        },
        Decision {
            index: usize::MAX,
            stop: true,
            ..ds[0]
        },
        ds[1],
    ]);
    let f = Function::fit(&ds).unwrap();
    let Function::Table(keys) = &f else {
        panic!("expected exact fallback")
    };
    assert_eq!(keys.len(), 1027);
    assert!(f.valid(4, 8));
    for d in &ds {
        assert_eq!(f.fires(d.row, d.context, d.index), d.stop);
    }
    assert!(!f.fires(ds[0].row, ds[0].context, 4096));
    ds.reverse();
    assert_eq!(Function::fit(&ds).unwrap(), f);
    ds.push(Decision {
        stop: !ds[0].stop,
        ..ds[0]
    });
    assert!(Function::fit(&ds).is_err());
}

#[test]
fn validation_and_machine_sized_boundaries() {
    let inputs = [graph(1), graph(1)];
    let ys = [vec![], vec![vec![1]]];
    let fit = |limits: &[usize]| fit_graph(&inputs, &ys, 1, 0, 1, 1, 1, Some(limits));
    assert!(fit(&[0, 1]).unwrap().is_empty());
    assert!(fit(&[1, 1]).unwrap().is_empty());
    assert!(fit(&[1]).is_err());
    assert!(fit(&[1, 0]).is_err());
    let mut m = model();
    let branch = |test| Function::Branch {
        test,
        yes: Box::new(Function::Leaf(true)),
        no: Box::new(Function::Leaf(false)),
    };
    m.function = branch(AtLeast {
        base: None,
        offset: usize::MAX,
    });
    assert_eq!(m.function.evaluate(&[0], &[], usize::MAX), Some(true));
    assert_eq!(m.predict_flat(&graph(1), Some(usize::MAX)), None);
    m.function = branch(Bit(usize::BITS as u8));
    assert!(!m.valid());
    m.function = branch(AtLeast {
        base: Some(Enc(0)),
        offset: usize::MAX,
    });
    assert!(!m.valid());
    let key = Key {
        index: 66001,
        row: vec![1],
        context: vec![1],
    };
    m.function = Function::Table(vec![key.clone()]);
    assert_eq!(
        m.predict_flat(&graph(1), Some(usize::MAX)).unwrap().len(),
        66001
    );
    m.function = Function::Table(vec![key.clone(), key]);
    assert!(!m.valid());
    assert!(Function::fit(&[]).is_err());
}

#[test]
fn changing_rows_do_not_use_fixed_row_shortcut() {
    let mut m = model();
    m.decoder.transition[0].bias = -1;
    assert_eq!(
        m.predict_flat(&graph(9), Some(usize::MAX)).unwrap(),
        [9, 8, 7, 6, 5, 4, 3, 2, 1]
    );
    m.function = Function::Table(vec![Key {
        index: 65537,
        row: vec![0],
        context: vec![9],
    }]);
    let mut seq = m.stream(&graph(9), Some(65538)).unwrap();
    assert_eq!(seq.next().unwrap().as_ref(), [9]);
    assert_eq!(seq.try_collect_flat().unwrap().len(), 65536);
}

#[test]
fn periodic_stop_and_affine_position_extrapolate_to_every_odd_byte() {
    let cases = [
        (2, 1024),
        (4, 1024),
        (6, 1024),
        (8, 1024),
        (10, 1024),
        (12, 1024),
        (14, 1024),
        (16, 1024),
        (24, 1024),
        (38, 1024),
        (52, 1024),
        (66, 1024),
        (222, 1024),
        (8, 273),
        (28, 3),
        (2, 0),
    ];
    let graphs = cases.map(|(x, _)| graph(x));
    let limits = cases.map(|(_, n)| n);
    let labels = cases.map(|(x, n)| {
        if x % 7 == 3 {
            vec![]
        } else {
            vec![vec![x]; (257 + 2 * usize::from(x)).min(n)]
        }
    });
    let mut m = fit_graph_generalizing(&graphs, &labels, 1, 0, 1, 1, 1, Some(&limits))
        .unwrap()
        .remove(0);
    assert!(m.function.is_symbolic());
    assert_eq!(
        m.function.any_of(),
        Some(vec![
            Test::Modulo {
                feature: Channel(0),
                modulus: 7,
                remainder: 3
            },
            Test::Deadline {
                context: [2, 0, 0, 0],
                row: [0; 8],
                offset: 257
            }
        ])
    );
    // No odd state or budget larger than 1024 is shown to the learner.
    for x in (1..=255u8).step_by(2) {
        let input = graph(x);
        let hit = if x % 7 == 3 {
            0
        } else {
            257 + 2 * usize::from(x)
        };
        for n in [0, 1, hit.saturating_sub(1), hit, hit + 1, usize::MAX] {
            let expected = vec![x; hit.min(n)];
            assert_eq!(m.predict_flat(&input, Some(n)).unwrap(), expected);
            assert_eq!(
                m.stream(&input, Some(n))
                    .unwrap()
                    .map(|r| r.as_ref()[0])
                    .collect::<Vec<_>>(),
                expected
            );
        }
    }
    // Recompute the modulo test at each changing state.
    m.decoder.transition[0].bias = -1;
    assert_eq!(m.predict_flat(&graph(13), None).unwrap(), [13, 12, 11]);
}

#[test]
fn two_independent_context_terms_preserve_censored_boundaries_and_extrapolate() {
    let cases = [
        (0, 0, 600),
        (0, 2, 600),
        (2, 0, 600),
        (2, 4, 600),
        (8, 2, 600),
        (14, 18, 600),
        (22, 12, 600),
        (2, 4, 0),
        (6, 8, 2),
        (30, 122, 597),
    ];
    let nodes = cases.map(|(a, b, _)| leaf(a, b));
    let roots: Vec<_> = (0..cases.len()).collect();
    let limits = cases.map(|(_, _, n)| n);
    let lengths = |a: u8, b: u8| 3 * usize::from(a) + 2 * usize::from(b) + 263;
    let labels = cases.map(|(a, b, n)| vec![vec![a, b]; n.min(lengths(a, b))]);
    let m = fit_tree_generalizing(&nodes, &roots, &labels, 2, 2, Some(&limits))
        .unwrap()
        .remove(0);
    assert_eq!(
        m.function.any_of(),
        Some(vec![Test::Deadline {
            context: [3, 2, 0, 0],
            row: [0; 8],
            offset: 263
        }])
    );
    assert_eq!(
        m.predict_forest_flat(&nodes, &roots, Some(&limits))
            .unwrap(),
        labels.map(|ys| ys.concat())
    );
    for a in (1..=255).step_by(2) {
        for b in [1, 31, 127, 255] {
            let expected = [a, b].repeat(lengths(a, b));
            assert_eq!(m.predict_flat(&[leaf(a, b)], None).unwrap(), expected);
        }
    }
}

fn branch(test: Test) -> Function {
    Function::Branch {
        test,
        yes: Box::new(Function::Leaf(true)),
        no: Box::new(Function::Leaf(false)),
    }
}

#[test]
fn the_first_hit_can_ignore_a_drifting_output_but_not_a_drifting_operand() {
    use crate::sequence::Head;
    let head = |weights| Head { weights, bias: 0 };
    let mut d = Decoder {
        length: head(vec![0]),
        initial: vec![head(vec![1]), head(vec![0])],
        transition: vec![
            head(vec![0, 1, 0, 0]),
            Head {
                weights: vec![0, 0, 1, 0],
                bias: 1,
            },
        ],
    };
    let deadline = branch(Test::Deadline {
        context: [0; 4],
        row: [2, 0, 0, 0, 0, 0, 0, 0],
        offset: 257,
    });
    let modulo = |i| {
        branch(Test::Modulo {
            feature: Channel(i),
            modulus: 7,
            remainder: 3,
        })
    };
    assert_eq!(deadline.count(&d, &[5], usize::MAX), Some(267));
    assert_eq!(modulo(0).count(&d, &[3], usize::MAX), Some(0));
    assert_eq!(modulo(1).count(&d, &[3], usize::MAX), None);
    assert_eq!(
        modulo(1).generate(&d, &[3], usize::MAX).unwrap(),
        [3, 0, 3, 1, 3, 2]
    );
    let expected: Vec<_> = (0..267).flat_map(|i| [5, i.min(255) as u8]).collect();
    assert_eq!(deadline.generate(&d, &[5], usize::MAX).unwrap(), expected);
    // Now the guard observes an evolving channel. Its deadline reaches
    // the fixed value 767 only after the first byte has saturated.
    d.transition[0].bias = 1;
    assert_eq!(deadline.count(&d, &[5], usize::MAX), None);
    assert_eq!(
        deadline.generate(&d, &[5], usize::MAX).unwrap().len(),
        2 * 767
    );
}

#[test]
fn affine_fit_uses_full_position_and_can_mix_row_and_context_bytes() {
    let states = [
        ([0, 0], [0]),
        ([0, 1], [0]),
        ([4, 0], [0]),
        ([0, 0], [2]),
        ([4, 5], [6]),
        ([128, 10], [2]),
    ];
    let mut samples = Vec::new();
    for (row, x) in &states {
        let offset =
            65539 + 17 * usize::from(row[0]) + 41 * usize::from(row[1]) + 251 * usize::from(x[0]);
        for index in [0, offset - 1, offset] {
            samples.push(Decision {
                row,
                context: x,
                index,
                stop: index == offset,
            });
        }
    }
    let p = Function::fit_generalizing(&samples).unwrap();
    assert_eq!(
        p,
        branch(Test::Deadline {
            context: [251, 0, 0, 0],
            row: [17, 41, 0, 0, 0, 0, 0, 0],
            offset: 65539
        })
    );
    samples.reverse();
    assert_eq!(p, Function::fit_generalizing(&samples).unwrap());
    let unseen = 65539 + (251 + 17 + 41) * 255;
    assert_eq!(p.evaluate(&[255, 255], &[255], unseen - 1), Some(false));
    assert_eq!(p.evaluate(&[255, 255], &[255], unseen), Some(true));
    let v = samples[0];
    samples.push(Decision { stop: !v.stop, ..v });
    assert!(Function::fit(&samples).is_err());
}

#[test]
fn unseen_residues_and_unsupported_rules() {
    let values: Vec<_> = (0..=254u8).step_by(2).map(|x| [x]).collect();
    let data: Vec<_> = values
        .iter()
        .map(|x| Decision {
            row: &[0],
            context: x,
            index: 0,
            stop: x[0] % 11 == 5,
        })
        .collect();
    let p = Function::fit_generalizing(&data).unwrap();
    assert_eq!(
        p,
        branch(Test::Modulo {
            feature: Enc(0),
            modulus: 11,
            remainder: 5
        })
    );
    for x in (1..=255).step_by(2) {
        assert_eq!(p.evaluate(&[0], &[x], 0), Some(x % 11 == 5));
    }
    // Repeating an example is not independent evidence of another period.
    let sparse: Vec<_> = data
        .iter()
        .filter(|d| !d.stop || d.context[0] <= 40)
        .copied()
        .collect();
    let repeated: Vec<_> = sparse
        .iter()
        .copied()
        .cycle()
        .take(4 * sparse.len())
        .collect();
    assert_ne!(Function::fit(&repeated).unwrap(), p);
    for (modulus, remainder) in [(0, 0), (1, 0), (3, 3), (7, 255)] {
        let bad = branch(Test::Modulo {
            feature: Channel(0),
            modulus,
            remainder,
        });
        assert_eq!(bad.evaluate(&[2], &[], 0), None);
    }
    let d = |offset| {
        branch(Test::Deadline {
            context: [255; 4],
            row: [255; 8],
            offset,
        })
    };
    let max = usize::MAX - 12 * 255 * 255;
    assert!(d(max).valid(4, 8));
    assert_eq!(
        d(max).evaluate(&[255; 8], &[255; 4], usize::MAX),
        Some(true)
    );
    assert!(!d(max + 1).valid(4, 8));
    assert!(!d(max).valid(3, 8));
    assert!(!d(max).valid(4, 7));
}

#[test]
fn the_wrapping_membership_fixture_still_needs_the_table() {
    let inputs: Vec<_> = (0..=255u8).map(graph).collect();
    let labels: Vec<_> = (0..=255u8)
        .map(|x| {
            if x.wrapping_mul(73) % 17 == 0 {
                vec![]
            } else {
                vec![vec![x]; 2]
            }
        })
        .collect();
    let m = fit_graph(&inputs, &labels, 1, 0, 1, 1, 1, Some(&[2; 256]))
        .unwrap()
        .remove(0);
    assert!(!m.function.is_symbolic());
    assert!(matches!(&m.function,Function::Table(keys) if keys.len()==16));
    assert!(
        fit_graph_generalizing(&inputs, &labels, 1, 0, 1, 1, 1, Some(&[2; 256]))
            .unwrap()
            .is_empty()
    );
    let data: Vec<_> = inputs
        .iter()
        .zip(&labels)
        .flat_map(|(g, ys)| {
            let x = g.nodes[0].as_slice();
            (0..ys.len().max(1)).map(move |index| Decision {
                row: x,
                context: x,
                index,
                stop: ys.is_empty(),
            })
        })
        .collect();
    assert_eq!(Function::fit(&data).unwrap(), m.function);
    assert!(Function::fit_generalizing(&data).is_err());
}
