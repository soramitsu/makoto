use super::*;

#[test]
fn one_bit_recovers_close_guards_after_a_boundary_hit() {
    let points = [
        [1, u64::MAX - 1],
        [0x1234_5678_9abc_def0, 0xe123_4567_89ab_cdef],
        [0x1248_1234_5678_9abc, 0x3456_789a_bcde_f012],
    ];
    check_boundary_pair(points, 4096, 2);
}

#[test]
fn one_bit_revisits_a_lone_change_after_a_deferred_relationship_hit() {
    // Setting the second field of training row [72, 88] equal to
    // its first exposes the outer guard. The bit sweep can reach
    // that same point before the deferred checks run.
    check_boundary_pair(
        [
            [72, 72],
            [0x1234_5678_9abc_def0, 0xe123_4567_89ab_cdef],
            [0x1248_1234_5678_9abc, 0x3456_789a_bcde_f012],
        ],
        4096,
        3,
    );
}

#[test]
fn one_bit_retries_a_lone_boundary_change_after_eleven_levels() {
    // The other two guards straddle the midpoint of a single fine cell.
    check_boundary_pair(
        [
            [1, u64::MAX - 1],
            [0xbde4_1234_5678_9abc, 0x7201_2345_6789_abcd],
            [0xbdf6_abcd_1234_5678, 0x2718_2818_2845_9045],
        ],
        4608,
        2,
    );
}

fn check_boundary_pair(points: [[u64; 2]; 3], bit_limit: usize, feedback_hits: usize) {
    let rows = [vec![33, 43], vec![72, 88], vec![230, 91]];
    let mut seen: std::collections::HashSet<_> = rows.iter().cloned().collect();
    let mut bits = 0;
    let mut stats = Stats::default();
    let model = learn_with_bit(
        &rows,
        &[64; 2],
        &[0; 3],
        8,
        |r, request| {
            assert!(seen.insert(r.to_vec()));
            let mut parity = false;
            let mut y = 0;
            for (i, &[a, b]) in points.iter().enumerate() {
                parity ^= a < r[0]; // Reversed operands.
                if a == r[0] {
                    parity ^= r[1] < b;
                    if b == r[1] {
                        y = i as u64 + 1;
                        break;
                    }
                }
            }
            bits += usize::from(request);
            Ok((y, request.then_some(parity)))
        },
        Ranking::Size,
        WORK_LIMIT,
        &[],
        QUERY_LIMIT,
        &mut stats,
    )
    .unwrap();
    let c = stats.coverage;
    assert_eq!(
        (c.found, c.feedback_found, c.corrections),
        (3, feedback_hits, 3)
    );
    assert_eq!((c.feedback_bits, c.feedback_queries), (bits, bits));
    assert!(bits <= bit_limit && bits < stats.queries && stats.queries <= QUERY_LIMIT);
    assert_eq!((c.probe_values, c.guidance_values), (0, 0));
    assert_eq!(c.checked, seen.len());
    for (i, point) in points.iter().enumerate() {
        assert_eq!(model.predict(point), Some(i as u64 + 1));
        assert!(seen.contains(&[point[0] + 1, point[1] - 1][..]));
        assert_eq!(model.predict(&[point[0] + 1, point[1] - 1]), Some(0));
    }
}

#[test]
fn one_bit_recovers_two_canceling_pairs_on_an_initially_flat_axis() {
    // The two y pairs each occupy one 128th of the word. The first
    // straddles its bin midpoint, the second its three-quarter mark.
    let points = [
        [0x8372_9d41, 0x3234_91d7],
        [0x64c2_3719, 0x33b1_a23d],
        [0xa7b1_4e53, 0xad25_f145],
        [0x45d3_c891, 0xadb9_3741],
    ];
    check_four_one_bit_guards(32, points, 4096);
}

#[test]
fn one_bit_recovers_pairs_still_flat_after_midpoints() {
    // Both y pairs share their top eight bits. Their first differing
    // bits are the ninth and tenth respectively.
    let points = [
        [0x824b_9ce1, 0x5242_11d1],
        [0x1631_cc15, 0x52af_6663],
        [0xe4a6_3417, 0xcf06_0495],
        [0x35c3_18d1, 0xcf73_65db],
    ];
    check_four_one_bit_guards(32, points, 16_384);
}

#[test]
fn one_bit_recovers_a_close_pair_alongside_two_visible_changes() {
    // The last two y values stay in the same 1/4096 interval but
    // straddle its midpoint.
    let points = [
        [0x4bae_fe61_6c0a_97ba, 0x1b11_6777_8a92_a15f],
        [0x8aed_3d49_5bb4_2a97, 0xf71b_a4b1_2dbb_7717],
        [0x329e_c70b_437a_32e5, 0xa6e2_3f51_abce_451d],
        [0xd57b_d211_b1d7_5c93, 0xa6ed_8bca_b0fb_1234],
    ];
    check_four_one_bit_guards(64, points, 16_384);
}

#[test]
fn one_bit_retries_a_cancelled_pair_beyond_the_fourteenth_bit() {
    // Both pairs disappear on the first sweep. The first pair straddles
    // a bin midpoint, while the second differs first at bit 15 from the top.
    let points = [
        [0x3137_e159_3adb_6012, 0x5830_2345_98dc_4c8c],
        [0x486a_b212_8b93_bea1, 0x59a0_4554_1122_1122],
        [0x7085_8553_145a_d2e7, 0x9281_4967_9343_5001],
        [0xa15e_8887_fe21_38a6, 0x9283_0734_c219_0020],
    ];
    check_four_one_bit_guards(64, points, 34_816);
}

#[test]
fn one_bit_finds_a_narrow_pair_between_dyadic_cuts() {
    // The second pair agrees through the top 16 bits. An off-center
    // cut exposes both changes after the first pair cancels.
    let points = [
        [0xe1cd_d721, 0x7043_371e],
        [0xd45b_0bc4, 0x70de_cc01],
        [0x4ef6_a56e, 0xba0d_b600],
        [0x2bcd_e54a, 0xba0d_b700],
    ];
    check_four_one_bit_guards(32, points, 34_816);
}

#[test]
fn one_bit_still_bisects_after_both_axes_are_flat_at_depth_ten() {
    let points = [
        [0x4dfe_f123, 0x410a_ba21],
        [0x3692_c321, 0x4132_f441],
        [0xacbe_a112, 0xb301_f561],
        [0xba54_0e17, 0xb31e_7526],
    ];
    check_four_one_bit_guards(32, points, 8192);
}

#[test]
fn one_bit_finds_narrow_pairs_near_the_edge_of_a_cell() {
    // The second pair stays in the outer quarter of a 2,048-way cell.
    // Exercise both an early and a late first change, on the second axis.
    for [a, b, c, d] in [
        [0x4240_0011, 0x43c0_2203, 0x5303_5000, 0x5303_8000],
        [0x410a_ba21, 0x4132_f441, 0x6001_4000, 0x6001_8000],
        [0x4240_0011, 0x43c0_2203, 0x5304_6000, 0x5306_6000],
        [0x5242_11d1, 0x52af_6663, 0x531b_1000, 0x531b_6000],
        [0x410a_ba21, 0x416a_f441, 0x6000_5000, 0x6001_7000],
    ] {
        let points = [
            [0x1234_5678, a],
            [0x3344_5566, b],
            [0xa739_2997, c],
            [0x8427_1911, d],
        ];
        check_four_one_bit_guards(32, points, 34_816);
    }
}

#[test]
fn one_bit_retries_when_both_pairs_hide_between_all_binary_cuts() {
    // Both pairs stay within a 2,048-way cell on the second axis.
    let points = [
        [0x1234_5678, 0x4109_0001],
        [0x3344_5566, 0x4119_0123],
        [0xa739_2997, 0x6169_0001],
        [0x8427_1911, 0x6179_0123],
    ];
    check_four_one_bit_guards(32, points, 13_312);
}

#[test]
fn one_bit_retries_flat_cells_near_thirds_and_edges() {
    let step = 1u64 << (32 - 11);
    let at = |cell: u64, part: u64| cell * step + part * (step / 16);
    for (a, b) in [
        // All binary probes miss both pairs. These straddle the two
        // cuts near one third and two thirds in separate fine cells.
        (at(201, 5), at(806, 11)),
        // An edge cut reveals one pair. The active sweep must then
        // find another pair in the outer eighth of an odd cell.
        (at(200, 15), at(807, 14)),
    ] {
        let targets = [a - 1024, a + 1024, b - 1024, b + 1024];
        for ys in [targets, targets.map(|y| (1 << 32) - y)] {
            let points = std::array::from_fn(|i| [0x1734_0011 + i as u64 * 0x2000_0000, ys[i]]);
            check_four_one_bit_guards(32, points, 14_336);
        }
    }
}

#[test]
fn one_bit_staggers_flat_cuts_in_opposite_blocks() {
    for width in [16, 32, 64] {
        let step = 1u64 << (width - 11);
        // The last of eight blocks probes 21/32 in its second cell.
        // Check its reflection and two unchanged neighboring blocks.
        for (cell, part) in [(1209, 21), (838, 11), (1201, 25), (846, 7)] {
            let center = cell * step + part * (step / 32);
            let radius = (step / 256).max(1);
            let (a, b) = (center - radius, center + radius);
            let mut seen = std::collections::HashSet::new();
            bit::probe(&[width], QUERY_LIMIT, false, |row| {
                assert!(seen.insert(row[0]));
                let bit = (a..b).contains(&row[0]);
                Ok(Some((feedback::Trace::from_bit(Some(bit)), false)))
            })
            .unwrap();
            for x in [a - 1, a, b - 1, b] {
                assert!(seen.contains(&x), "{width} {cell} {x}");
            }
            assert!(seen.len() <= 34_816);
        }
    }
}

#[test]
fn one_bit_stops_a_flat_retry_after_two_distinct_brackets() {
    let step = 1u64 << (32 - 11);
    // The first interval flips both probes. They reveal only one
    // pair. Continue to the second interval before stopping the retry.
    let xs = [
        201 * step + step / 4,
        201 * step + 3 * step / 4,
        421 * step + 10 * step / 16,
        421 * step + 12 * step / 16,
    ];
    for axis in 0..2 {
        let mut seen = std::collections::HashSet::new();
        let mut attempts = 0;
        bit::probe(&[32; 2], QUERY_LIMIT, false, |row| {
            let x = row[axis];
            seen.insert(x);
            attempts += 1;
            let bit = xs.iter().fold(false, |v, &t| v ^ (x < t));
            Ok(Some((feedback::Trace::from_bit(Some(bit)), false)))
        })
        .unwrap();
        for x in xs {
            assert!(seen.contains(&x) && seen.contains(&(x - 1)));
        }
        assert!(attempts < 10_000, "{attempts}");
    }
}

#[test]
fn one_bit_bisects_the_eighth_next_to_the_midpoint_after_an_early_retry() {
    // The second pair contains the 9/16 cut but neither neighbor at
    // 1/2 or 4/7. The first pair appears after one flat sweep.
    let points = [
        [0x1234_5678, 0x4240_0011],
        [0x3344_5566, 0x43c0_2203],
        [0xa739_2997, 0x5311_d000],
        [0x8427_1911, 0x5312_2000],
    ];
    check_four_one_bit_guards(32, points, 26_624);
}

#[test]
fn one_bit_staggers_cuts_after_two_or_more_flat_sweeps() {
    // The first pair becomes visible at depth ten. The second pair
    // contains 7/16 of its fine cell, just beyond the 3/7 cut.
    let points = [
        [0x1234_5678, 0x410a_ba21],
        [0x3344_5566, 0x416a_f441],
        [0xa739_2997, 0x530d_f000],
        [0x8427_1911, 0x530f_0000],
    ];
    check_four_one_bit_guards(32, points, 26_624);
}

#[test]
fn one_bit_staggers_the_first_retry_at_both_ends_and_near_quarters() {
    // The first pair appears only after the initial grid. The second
    // straddles 1/32, 1/16, 25/128 or 97/128 of an even fine cell. Reflect
    // it into an odd cell and require both orientations to work.
    for cut in [0x5341_0000, 0x5302_0000, 0x5306_4000, 0x5318_4000] {
        for center in [cut, (1u64 << 32) - cut] {
            let points = [
                [0x1234_5678, 0x4240_0011],
                [0x3344_5566, 0x43c0_2203],
                [0xa739_2997, center - 0x1000],
                [0x8427_1911, center + 0x1000],
            ];
            check_four_one_bit_guards(32, points, 34_816);
        }
    }
}

#[test]
fn one_bit_staggers_the_last_binary_retry() {
    // The first pair straddles a depth-eleven boundary. In the other
    // cell only the cut at 11/12 (or its reflection) reveals the pair.
    for center in [0x531d_5555, (1u64 << 32) - 0x531d_5555] {
        let points = [
            [0x1234_5678, 0x411c_0011],
            [0x3344_5566, 0x4124_2233],
            [0xa739_2997, center - 0x1000],
            [0x8427_1911, center + 0x1000],
        ];
        check_four_one_bit_guards(32, points, 34_816);
    }
}

#[test]
fn one_bit_reaches_the_first_quarter_of_an_outer_eighth() {
    for center in [0x3410_0000, (1u64 << 32) - 0x3410_0000] {
        let points = [
            [0x1234_5678, 0x1304_0311],
            [0x3344_5566, 0x854a_a211],
            [0xa739_2997, center - 0x1000],
            [0x8427_1911, center + 0x1000],
        ];
        check_four_one_bit_guards(32, points, 2_048);
    }
}

#[test]
fn one_bit_staggers_short_and_deep_cuts_in_reflected_cells() {
    // One pair is initially visible or straddles a later grid line.
    // The other pair fits tightly around a nonbinary or staggered cut.
    // Reflect the outer guards to check both sides of each block.
    for (depth, phase, part, divisor) in [
        (7, 0, 3, 64),
        (7, 0, 7, 8),
        (7, 4, 1, 8),
        (7, 4, 15, 32),
        (7, 2, 87, 128),
        (7, 3, 239, 256),
        (7, 3, 7, 8),
        // The first quarter of the gap from 128 to 205 in 512ths.
        (7, 4, 589, 2048),
        // The next group splits the same gap from the other end.
        (7, 20, 743, 2048),
        (7, 6, 45, 128),
        (7, 7, 9, 32),
        (7, 7, 179, 256),
        (7, 0, 3, 32),
        (7, 1, 205, 512),
        (7, 1, 9, 32),
        (7, 3, 51, 256),
        (7, 3, 49, 128),
        (7, 3, 29, 64),
        (7, 5, 5, 16),
        (7, 5, 11, 32),
        (7, 5, 51, 256),
        (7, 5, 27, 128),
        (7, 2, 23, 256),
        (7, 2, 13, 128),
        // First third of the gap from 307/512 to 3/4.
        (7, 3, 499, 768),
        (7, 2, 9, 64),
        (7, 2, 23, 128),
        (7, 2, 7, 32),
        (7, 2, 7, 16),
        (7, 2, 15, 32),
        (7, 2, 443, 512),
        (7, 3, 3, 64),
        (7, 3, 1, 16),
        (7, 4, 57, 128),
        (7, 1, 19, 32),
        (7, 4, 19, 32),
        (7, 5, 7, 8),
        (7, 6, 3, 64),
        (7, 7, 7, 64),
        (7, 4, 205, 512),
        (7, 7, 41, 256),
        (8, 0, 109, 112),
        (8, 1, 3, 40),
        (8, 5, 3, 40),
        (8, 3, 27, 32),
        (8, 6, 47, 128),
        (8, 1, 11, 64),
        (8, 2, 11, 64),
        (8, 4, 31, 32),
        (8, 1, 25, 64),
        (8, 5, 9, 32),
        (8, 5, 31, 128),
        (9, 6, 3, 64),
        (9, 0, 5, 64),
        (9, 3, 3, 64),
        (9, 1, 43, 128),
        (9, 6, 11, 25),
        (9, 6, 31, 64),
        (9, 1, 91, 256),
        (9, 6, 165, 256),
        (10, 3, 3, 16),
        (10, 5, 1, 48),
        (10, 2, 2, 5),
        (10, 6, 3, 5),
        (10, 1, 1, 8),
        (10, 0, 5, 12),
    ] {
        for width in [32, 64] {
            let grid = 1u64 << (width - depth);
            let pivot = (1u64 << (width - 2)) + grid;
            let (block, cell, radius, limit) = if depth == 7 {
                (80, grid, 5 * grid, 3_072)
            } else if depth == 8 || (depth == 10 && part == 3) {
                // The cuts near 3/16 follow both center probes.
                (1200, 1u64 << (width - 11), grid / 4, 30_720)
            } else if depth == 9 && matches!(part, 31 | 91 | 165) {
                // These cuts follow both probes near 7/16, on
                // the twelfth or thirteenth pass.
                (1200, 1u64 << (width - 11), grid / 4, 29_184)
            } else {
                (1200, 1u64 << (width - 11), grid / 4, 26_624)
            };
            let center =
                (block + phase) * cell + ((u128::from(cell) * part + divisor / 2) / divisor) as u64;
            let targets = [
                pivot - radius,
                pivot + radius,
                center - cell / 4096,
                center + cell / 4096,
            ];
            let max = u64::MAX >> (64 - width);
            for ys in [targets, targets.map(|y| max - y)] {
                let points = std::array::from_fn(|i| [0x1734_0011 + i as u64 * 0x2000_0000, ys[i]]);
                check_four_one_bit_guards(width, points, limit);
            }
        }
    }
}

#[test]
fn one_bit_staggers_end_cells_after_the_last_flat_pass() {
    // Neither pair crosses a binary grid line. The first straddles
    // the flat cut near 1/3. The second needs a later cut.
    for width in [32, 64] {
        let step = 1u64 << (width - 11);
        let a = 201 * step + 10 * step / 32;
        for (cell, part, limit) in [(1207, 104, 20_480), (1200, 42, 24_576), (1207, 35, 24_576)] {
            let b = cell * step + part * step / 128;
            let d = step / 256;
            let targets = [a - d, a + d, b - d, b + d];
            let max = u64::MAX >> (64 - width);
            for ys in [targets, targets.map(|y| max - y)] {
                let points = std::array::from_fn(|i| [0x1734_0011 + i as u64 * 0x2000_0000, ys[i]]);
                check_four_one_bit_guards(width, points, limit);
            }
        }
    }
}

#[test]
fn one_bit_finds_a_pair_near_an_edge_and_another_at_the_midpoint() {
    // Neither pair changes a bit at a binary grid line. The first is
    // near an edge of a fine cell, the second is midway through another.
    let step = 1u64 << (64 - 11);
    let a = 327 * step + 3 * (step / 32);
    let b = 882 * step + step / 2;
    let ys = [
        a - step / 512,
        a + step / 512,
        b - step / 512,
        b + step / 512,
    ];
    for values in [ys, ys.map(|y| u64::MAX - y)] {
        let points = std::array::from_fn(|i| [0x1734_0011 + i as u64 * 0x2000_0000, values[i]]);
        check_four_one_bit_guards(64, points, 23_000);
    }
}

#[test]
fn one_bit_tries_rounded_thirds_after_a_flat_sweep() {
    // Only the cut near two thirds lands inside the second pair.
    let points = [
        [0x1234_5678, 0x4240_0011],
        [0x3344_5566, 0x43c0_2203],
        [0xa739_2997, 0x5315_4000],
        [0x8427_1911, 0x5315_f000],
    ];
    check_four_one_bit_guards(32, points, 34_816);
    // Both sides of the cell, between the exact third and its
    // nearest 64th. Neither exact thirds nor the adjacent eighths work.
    for [a, b] in [[0x530a_1000, 0x530a_9000], [0x5315_7000, 0x5315_f000]] {
        let mut shifted = points;
        shifted[2][1] = a;
        shifted[3][1] = b;
        check_four_one_bit_guards(32, shifted, 34_816);
    }
}

#[test]
fn one_bit_keeps_sevenths_for_deeper_retries() {
    // The first pair appears at depth ten. The second fits between
    // the quarter and the third, straddling the two-sevenths cut.
    let points = [
        [0x1234_5678, 0x410a_ba21],
        [0x3344_5566, 0x416a_f441],
        [0xa739_2997, 0x5308_e000],
        [0x8427_1911, 0x5309_f000],
    ];
    check_four_one_bit_guards(32, points, 34_816);
}

#[test]
fn one_bit_checks_the_inner_quarters_with_two_visible_changes() {
    // The close pair lies in the third quarter of a root cell.
    let points = [
        [0x1234_5678, 0x1304_0311],
        [0x3344_5566, 0x854a_a211],
        [0xa739_2997, 0x334a_0000],
        [0x8427_1911, 0x3351_0000],
    ];
    check_four_one_bit_guards(32, points, 3_072);
    // Retain the boundaries of the eighths as well. Both guards
    // straddle the first one and are missed by quarter points alone.
    let mut across = points;
    across[2][1] = 0x323c_0000;
    across[3][1] = 0x3244_0000;
    check_four_one_bit_guards(32, across, 2_048);
}

#[test]
fn one_bit_separates_inner_guards_in_the_same_binary_cell() {
    check_inner_guards([0x5331_0001, 0x5336_0123, 0xb136_8821]);
}

#[test]
fn one_bit_brackets_the_midpoint_behind_a_shared_guard() {
    check_inner_guards([0x5300_0123, 0x5316_0123, 0xb136_8821]);
    check_inner_guards([0x50ec_0123, 0x50ff_0123, 0xb136_8821]);
}

#[test]
fn one_bit_splits_the_outer_tenths_behind_a_shared_guard() {
    // Two inner thresholds sit between the 80% and 90% cuts. Mirror
    // the interval to check the other edge and the opposite cell parity.
    let ys = [
        0x23ae_3123_4567_89ab,
        0x23b8_abcd_ef01_2345,
        0xb136_8821_89ab_3210,
    ];
    check_inner_budget(64, ys, 896);
    check_inner_budget(64, ys.map(|y| u64::MAX - y), 896);
}

#[test]
fn one_bit_keeps_the_fifth_next_to_the_staggered_cut() {
    // These two changes straddle the one-fifth cut but lie entirely
    // between the new staggered cut and the three-tenths cut.
    let ys = [0x405a_1234, 0x407a_3456, 0xa926_1951];
    check_inner_guards(ys);
    check_inner_guards(ys.map(|y| u32::MAX as u64 - y));
}

#[test]
fn one_bit_checks_just_inside_the_fifths_behind_a_shared_guard() {
    // A narrow pair between one fifth and one quarter. Reflection
    // also swaps the parity of the containing root cell.
    let ys = [0x226e_1000, 0x2271_2000, 0xaa54_1267];
    check_inner_guards(ys);
    check_inner_guards(ys.map(|y| u32::MAX as u64 - y));
}

#[test]
fn one_bit_staggers_quarters_and_fifths_behind_a_shared_guard() {
    let step = 1u64 << (64 - 7);
    for offset in [step / 4, step * 29 / 48] {
        let cut = 42 * step + offset;
        let ys = [cut - step / 1024, cut + step / 1024, 91 * step + 71];
        check_inner_budget(64, ys, 1_024);
        check_inner_budget(64, ys.map(|y| u64::MAX - y), 1_024);
    }
}

#[test]
fn one_bit_brackets_the_quarter_without_losing_the_nearby_tenth() {
    // In the reflected cell the two pairs straddle 9/32 and 3/10.
    // Neither pair straddles the other's cut.
    for width in [32, 64] {
        let step = 1u64 << (width - 7);
        let max = u64::MAX >> (64 - width);
        for (offset, limit) in [(step * 23 / 32, 1_280), (step * 7 / 10, 1_984)] {
            let cut = 32 * step + offset;
            let ys = [cut - step / 512, cut + step / 512, 91 * step + 71];
            check_inner_budget(width, ys, limit);
            check_inner_budget(width, ys.map(|y| max - y), limit);
        }
    }
}

#[test]
fn one_bit_splits_narrow_pairs_across_a_shared_block() {
    for width in [32, 64] {
        let step = 1u64 << (width - 7);
        let max = u64::MAX >> (64 - width);
        // One cut from each changed part of a block. At 64 bits the
        // numerator for 205/256 needs more than a word before division.
        for (cell, p, q) in [
            (48, 7u128, 12),
            (48, 7, 8),
            (48, 2, 3),
            (54, 1, 16),
            (54, 31, 64),
            (50, 9, 16),
            (50, 15, 16),
            (58, 25, 64),
            (50, 3, 4),
            (54, 5, 6),
            (54, 63, 64),
            (48, 1, 2),
            (54, 1, 3),
            (55, 53, 64),
            (55, 47, 60),
            (55, 13, 18),
            (52, 6, 25),
            (52, 11, 24),
            (52, 205, 256),
        ] {
            let cut = cell * step + (u128::from(step) * p / q) as u64;
            let ys = [cut - step / 1024, cut + step / 1024, 91 * step + 5];
            check_inner_budget(width, ys, 1_792);
            check_inner_budget(width, ys.map(|y| max - y), 1_792);
        }
    }
}

#[test]
fn one_bit_splits_narrow_pairs_next_to_an_inner_grid_line() {
    let step = 1u64 << (64 - 7);
    // Probing the grid line must keep the three-tenths cut in the
    // same cell. Both pairs are narrower than the old interior gaps.
    for offset in [step / 128, step * 3 / 10] {
        let cut = 20 * step + offset;
        let ys = [cut - step / 512, cut + step / 512, 93 * step + 71];
        check_inner_budget(64, ys, 1_984);
        check_inner_budget(64, ys.map(|y| u64::MAX - y), 1_984);
    }
}

#[test]
fn one_bit_stops_on_well_separated_inner_changes() {
    check_inner_budget(32, [0x1256_7711, 0x5a22_12cd, 0xb136_8821], 192);
}

#[test]
fn one_bit_resumes_outer_search_before_refining_a_single_inner_change() {
    let step = 1u64 << (32 - 7);
    // The two close guards straddle a 1/128 cut but share a 1/32
    // interval. Only the distant singleton is visible initially.
    let xs = [70 * step + 13, 101 * step - 7, 101 * step + 11];
    let ys = [11 * step + 5, 50 * step + 11, 91 * step + 5];
    for axis in 0..2 {
        for cached in [None, Some(69 * step), Some(70 * step + step / 2)] {
            let mut seen = std::collections::HashSet::new();
            let mut found = 0;
            bit::probe(&[32; 2], QUERY_LIMIT, false, |row| {
                assert!(seen.insert([row[0], row[1]]));
                let (a, b) = (row[axis], row[1 - axis]);
                let mut parity = false;
                let mut wrong = false;
                for (x, y) in xs.into_iter().zip(ys) {
                    parity ^= (a < x) ^ (a == x && b < y);
                    wrong |= (a, b) == (x, y);
                }
                found += usize::from(wrong);
                // A cached quarter or bisection point may lack a bit.
                let bit = (Some(a) != cached).then_some(parity);
                Ok(Some((feedback::Trace::from_bit(bit), wrong)))
            })
            .unwrap();
            assert_eq!(found, 3);
            assert!(seen.len() <= 512, "{}", seen.len());
        }
    }
}

#[test]
fn one_bit_limits_the_cost_of_a_single_nested_change() {
    // No second pair to uncover. The entire inner grid must fit.
    let (x, y) = (0x6419_8221, 0x3476_fabe);
    let mut seen = std::collections::HashSet::new();
    bit::probe(&[32; 2], QUERY_LIMIT, false, |r| {
        assert!(seen.insert([r[0], r[1]]));
        let parity = (r[0] < x) ^ (r[0] == x && r[1] < y);
        Ok(Some((feedback::Trace::from_bit(Some(parity)), r == [x, y])))
    })
    .unwrap();
    assert!(seen.contains(&[x, y]) && seen.contains(&[x, y - 1]));
    assert!(seen.len() <= 1_792, "{}", seen.len());
}

fn check_inner_guards(ys: [u64; 3]) {
    check_inner_budget(32, ys, 1_984);
}

fn check_inner_budget(width: u32, ys: [u64; 3], bit_limit: usize) {
    let x = 0x6419_8221u64 << (width - 32);
    let rows = [vec![31, 48], vec![77, 98], vec![233, 91]];
    let mut seen: std::collections::HashSet<_> = rows.iter().cloned().collect();
    let mut stats = Stats::default();
    let model = learn_with_bit(
        &rows,
        &[width; 2],
        &[0; 3],
        8,
        |r, request| {
            assert!(seen.insert(r.to_vec()));
            let mut bit = r[0] < x;
            let mut label = 0;
            if r[0] == x {
                for (i, &y) in ys.iter().enumerate() {
                    bit ^= r[1] < y;
                    if r[1] == y {
                        label = i as u64 + 1;
                        break;
                    }
                }
            }
            Ok((label, request.then_some(bit)))
        },
        Ranking::Size,
        WORK_LIMIT,
        &[],
        QUERY_LIMIT,
        &mut stats,
    )
    .unwrap();
    let c = stats.coverage;
    assert_eq!((c.feedback_found, c.corrections), (3, 3));
    assert_eq!(c.feedback_bits, c.feedback_queries);
    assert!(c.feedback_bits <= bit_limit, "{}", c.feedback_bits);
    assert_eq!(seen.len(), rows.len() + stats.queries);
    assert_eq!((c.probe_values, c.guidance_values), (0, 0));
    for (i, y) in ys.into_iter().enumerate() {
        assert_eq!(model.predict(&[x, y]), Some(i as u64 + 1));
        assert_eq!(model.predict(&[x, y - 1]), Some(0));
        assert_eq!(model.predict(&[x + 1, y]), Some(0));
    }
}

#[test]
fn one_bit_flat_sweep_hands_a_new_disagreement_to_interval_search() {
    let (lo, hi) = (0x4d32_1421, 0x4d72_1420);
    let mut stats = Stats::default();
    let model = learn_with_bit(
        &[vec![31, 48], vec![77, 98], vec![233, 91]],
        &[32; 2],
        &[0; 3],
        8,
        |r, request| {
            Ok((
                u64::from((lo..=hi).contains(&r[0])),
                request.then_some(false),
            ))
        },
        Ranking::Size,
        WORK_LIMIT,
        &[],
        QUERY_LIMIT,
        &mut stats,
    )
    .unwrap();
    let c = stats.coverage;
    assert_eq!((c.feedback_found, c.range_guards, c.corrections), (1, 1, 0));
    assert!(c.feedback_bits <= 2 * (128 + 1023));
    for x in [lo - 1, lo, hi, hi + 1] {
        assert_eq!(
            model.predict(&[x, 1234]),
            Some(u64::from((lo..=hi).contains(&x)))
        );
    }
}

// Each x comparison is hidden until the corresponding y matches.
fn check_four_one_bit_guards(width: u32, points: [[u64; 2]; 4], bit_limit: usize) {
    let rows = [vec![31, 48], vec![77, 98], vec![233, 91]];
    let mut seen: std::collections::HashSet<_> = rows.iter().cloned().collect();
    let mut bits = 0;
    let mut stats = Stats::default();
    let model = learn_with_bit(
        &rows,
        &[width; 2],
        &[0; 3],
        8,
        |r, request| {
            assert!(seen.insert(r.to_vec()));
            let mut parity = false;
            let mut label = 0;
            for (i, &[x, y]) in points.iter().enumerate() {
                parity ^= r[1] < y;
                if r[1] == y {
                    parity ^= x < r[0];
                    if x == r[0] {
                        label = i as u64 + 1;
                        break;
                    }
                }
            }
            bits += usize::from(request);
            Ok((label, request.then_some(parity)))
        },
        Ranking::Size,
        WORK_LIMIT,
        &[],
        QUERY_LIMIT,
        &mut stats,
    )
    .unwrap();
    let c = stats.coverage;
    assert_eq!((c.feedback_found, c.found, c.corrections), (4, 4, 4));
    assert_eq!((c.probe_values, c.guidance_values, c.refits), (0, 0, 0));
    assert_eq!((c.feedback_bits, c.feedback_queries), (bits, bits));
    assert!(
        bits <= bit_limit && stats.queries <= QUERY_LIMIT,
        "{bits} bit requests at width {width} for {points:?}"
    );
    assert_eq!(seen.len(), rows.len() + stats.queries);
    for (i, &[x, y]) in points.iter().enumerate() {
        assert_eq!(model.predict(&[x, y]), Some(i as u64 + 1));
        for a in x - 1..=x + 1 {
            for b in y - 1..=y + 1 {
                assert!(seen.contains(&[a, b][..]));
                if [a, b] != [x, y] {
                    assert_eq!(model.predict(&[a, b]), Some(0));
                }
            }
        }
    }
}

#[test]
fn one_bit_flat_retry_reuses_the_grid_and_respects_remaining_attempts() {
    // Each optional flat pass requires a full level beyond the reserve.
    for limit in [
        511,
        656,
        1800,
        4096,
        5119,
        5120,
        6144,
        10_239,
        10_240,
        14_335,
        14_336,
        QUERY_LIMIT,
    ] {
        let mut seen = std::collections::HashSet::new();
        bit::probe(&[32, 64], limit, false, |row| {
            assert!(seen.insert(row.to_vec()));
            Ok(Some((feedback::Trace::from_bit(Some(false)), false)))
        })
        .unwrap();
        let levels = (limit.saturating_sub(4096) / 1024).min(2);
        let last = (limit.saturating_sub(6144) / 4096).min(2);
        assert_eq!(
            seen.len(),
            limit.min(2 * (128 + 1023)) + levels * 1024 + last * 4096
        );
    }
}

#[test]
fn one_bit_fills_the_word_edges_on_flat_and_boundary_changes() {
    // The sparse edge samples agree across both adjacent changes.
    // A flat sweep or a separate change at the far end triggers a
    // dense check, even if another change lies in the interior.
    for other in [None, Some([0x3812_3456, u32::MAX as u64 - 37])] {
        let mut seen = std::collections::HashSet::new();
        bit::probe(&[32], QUERY_LIMIT, false, |row| {
            assert!(seen.insert(row[0]));
            let mut bit = row[0] == 5;
            if let Some([lo, hi]) = other {
                bit ^= (lo..hi).contains(&row[0]);
            }
            Ok(Some((feedback::Trace::from_bit(Some(bit)), false)))
        })
        .unwrap();
        assert!((4..=6).all(|x| seen.contains(&x)));
    }
}

#[test]
fn one_bit_follows_nested_guards_near_either_word_edge() {
    // Three outer changes share one sparse edge interval. After
    // resolving it, check the opposite end of the inner field too.
    for flip_x in [false, true] {
        for flip_y in [false, true] {
            let points = [[6, 11], [10, 22], [14, 62]].map(|[x, y]| {
                [
                    if flip_x { u64::MAX - x } else { x },
                    if flip_y { u64::MAX - y } else { y },
                ]
            });
            check_boundary_pair(points, 200, 3);
        }
    }
}

#[test]
fn one_bit_resolves_three_edge_changes_before_interior_refinement() {
    let mut seen = std::collections::HashSet::new();
    bit::probe(&[32], QUERY_LIMIT, false, |r| {
        let x = r[0];
        assert!(seen.insert(x));
        let bit = (x < 6) ^ (x < 9) ^ (x < 12);
        Ok(Some((feedback::Trace::from_bit(Some(bit)), false)))
    })
    .unwrap();
    assert!((0..64).all(|x| seen.contains(&x)));
    assert!(seen.len() <= 160);
}

#[test]
fn one_bit_bisects_three_visible_changes_without_filling_both_edges() {
    for xs in [[6, 19, 35], [6, 0x2410_0000, 0x2910_0000]] {
        let mut seen = std::collections::HashSet::new();
        bit::probe(&[32], QUERY_LIMIT, false, |r| {
            assert!(seen.insert(r[0]));
            let bit = xs.iter().fold(false, |b, &x| b ^ (r[0] < x));
            Ok(Some((feedback::Trace::from_bit(Some(bit)), false)))
        })
        .unwrap();
        for x in xs {
            assert!(seen.contains(&x) && seen.contains(&(x - 1)));
        }
        assert!(seen.len() < 112);
    }
}

#[test]
fn one_bit_skips_flat_edge_fill_when_another_field_changes() {
    for axis in 0..2 {
        let mut seen = std::collections::HashSet::new();
        let x = 0x6419_8221;
        bit::probe(&[32; 2], QUERY_LIMIT, false, |row| {
            assert!(seen.insert(row.to_vec()));
            Ok(Some((
                feedback::Trace::from_bit(Some(row[axis] < x)),
                false,
            )))
        })
        .unwrap();
        assert!(seen.len() <= 210);
        assert!(seen.iter().any(|row| row[axis] == x));
        assert!(seen.iter().any(|row| row[axis] == x - 1));
    }
}

#[test]
fn one_bit_checks_flat_midpoints_before_filling_edges() {
    // Both changes fit between adjacent sixteenths. The first field
    // should still have sparse edges when the second field separates.
    for axis in 0..2 {
        let mut seen = std::collections::HashSet::new();
        let (lo, hi) = (0x2412_3456, 0x2912_3456);
        bit::probe(&[32; 2], QUERY_LIMIT, false, |row| {
            assert!(seen.insert(row.to_vec()));
            let bit = (lo..hi).contains(&row[axis]);
            Ok(Some((feedback::Trace::from_bit(Some(bit)), false)))
        })
        .unwrap();
        for x in [lo - 1, lo, hi - 1, hi] {
            assert!(seen.iter().any(|row| row[axis] == x));
        }
        assert!(!seen.iter().any(|row| row[1 - axis] == 2));
        assert!(seen.len() <= 2_480);
    }
}

#[test]
fn one_bit_bisects_four_inner_guards_from_their_endpoints() {
    for width in [16, 32, 64] {
        let max = u64::MAX >> (64 - width);
        let step = 1u64 << (width - 3);
        let xs = [1, 3, 5, 7].map(|i| i * step + 17);
        let ys = [4, 2, 6, 1].map(|i| i * step + 3);
        for cached in [false, true] {
            let mut seen = std::collections::HashSet::new();
            let mut inner = 0;
            bit::probe(&[width; 2], QUERY_LIMIT, false, |row| {
                let (x, y) = (row[0], row[1]);
                assert!(seen.insert((x, y)));
                let mut bit = false;
                let mut hit = false;
                for (&a, &b) in xs.iter().zip(&ys) {
                    bit ^= x < a;
                    if x == a {
                        bit ^= y < b;
                        hit = y == b;
                    }
                }
                // All root sweeps hold one field at the same background.
                let nested = x != max / 7 && y != max / 7;
                inner += usize::from(nested);
                let missing = cached && nested && (y == 0 || y == max);
                Ok(Some((
                    feedback::Trace::from_bit((!missing).then_some(bit)),
                    hit,
                )))
            })
            .unwrap();
            for (&a, &b) in xs.iter().zip(&ys) {
                assert!(seen.contains(&(a, b)) && seen.contains(&(a, b - 1)));
            }
            // Each real guard and its neighbor need two endpoints.
            // Missing bits cost at most one more attempt per endpoint.
            let overhead = if cached { 8 } else { 4 };
            assert!(inner <= 4 * (width as usize + overhead), "{inner}");
        }
    }
}

#[test]
fn one_bit_skips_redundant_quarters_between_close_landmarks() {
    for width in [16, 32, 64] {
        let step = 1u64 << (width - 7);
        let unit = step / 512;
        let mut seen = std::collections::HashSet::new();
        bit::probe(&[width], QUERY_LIMIT, false, |row| {
            assert!(seen.insert(row[0]));
            let bit = (7 * step + 3..55 * step + 5).contains(&row[0]);
            Ok(Some((feedback::Trace::from_bit(Some(bit)), false)))
        })
        .unwrap();
        // The neighbors bracketing the omitted quarter remain in
        // both halves of the block, even without the extra cuts.
        for block in (0..128).step_by(16) {
            for (lane, lo) in [(2, 348), (4, 352)] {
                let start = (block + lane) * step;
                let end = (block + 16 - lane) * step;
                for part in [lo, 384, 410] {
                    let expected = part != 384;
                    assert_eq!(seen.contains(&(start + part * unit)), expected);
                    assert_eq!(seen.contains(&(end - part * unit)), expected);
                }
            }
        }
        assert!(seen.len() <= 1_768);
    }
}

#[test]
fn one_bit_checks_both_short_edge_offsets_in_reflected_blocks() {
    for width in [16, 32, 64] {
        let step = 1u64 << (width - 7);
        // After two obvious changes, only the cut near the edge
        // can reveal the pair. Test both halves of each block.
        for (cell, part) in [
            (3, 13),
            (12, 3),
            (19, 14),
            (28, 2),
            (35, 14),
            (108, 2),
            (51, 13),
            (60, 3),
        ] {
            let center = cell * step + part * (step / 16);
            let radius = (step / 4096).max(1);
            let xs = [
                7 * step + 3,
                71 * step + 7,
                center - radius,
                center + radius,
            ];
            let mut seen = std::collections::HashSet::new();
            bit::probe(&[width], QUERY_LIMIT, false, |row| {
                assert!(seen.insert(row[0]));
                let bit = xs.iter().fold(false, |v, &x| v ^ (row[0] < x));
                Ok(Some((feedback::Trace::from_bit(Some(bit)), false)))
            })
            .unwrap();
            for x in xs {
                assert!(
                    seen.contains(&x) && seen.contains(&(x - 1)),
                    "{width} {cell} {x}"
                );
            }
            assert!(seen.len() <= 1_768);
        }
    }
}

#[test]
fn one_bit_alternates_quarter_splits_across_short_groups() {
    for width in [16, 32, 64] {
        let step = 1u64 << (width - 7);
        let mut seen = std::collections::HashSet::new();
        bit::probe(&[width], QUERY_LIMIT, false, |row| {
            assert!(seen.insert(row[0]));
            let bit = (7 * step + 3..55 * step + 5).contains(&row[0]);
            Ok(Some((feedback::Trace::from_bit(Some(bit)), false)))
        })
        .unwrap();
        // The gap spans 77 units. On a 16-bit word, take the
        // rounded-down quarter from the chosen end.
        let unit = step / 512;
        let from_low = 128 * unit + 77 * unit / 4;
        let from_high = 205 * unit - 77 * unit / 4;
        for block in (0..128).step_by(64) {
            for (lane, offset) in [
                (4, from_low),
                (20, from_low),
                (36, from_high),
                (52, from_high),
            ] {
                let x = lane * step + offset;
                assert!(seen.contains(&(block * step + x)));
                assert!(seen.contains(&((block + 64) * step - x)));
            }
        }
    }
}

#[test]
fn one_bit_subdivides_the_observed_gap_with_label_only_rows() {
    for width in [16, 32, 64] {
        let step = 1u64 << (width - 7);
        let unit = step / 512;
        // A cached endpoint moves the midpoint from 443 to 449.
        // In the next cell, losing 307 moves the lower endpoint of
        // the one-third split back to 284. Round after scaling.
        for (cell, missing, split) in [
            // In the outer blocks, split the same gap at a quarter.
            // An absent upper endpoint still changes the split.
            (114, 0, 410 * unit + 66 * unit / 4),
            (114, 476, 410 * unit + 78 * unit / 4),
            (13, 0, 102 * unit - 66 * unit / 4),
            (13, 36, 102 * unit - 78 * unit / 4),
            (82, 0, 443 * unit),
            (82, 476, 449 * unit),
            (82, 443, 443 * unit),
            (83, 0, 307 * unit + 77 * unit / 3),
            (83, 307, 284 * unit + 100 * unit / 3),
        ] {
            let start = cell * step;
            let center = start + split;
            let radius = 4 * unit;
            let xs = [
                12 * step + 3,
                31 * step + 7,
                center - radius,
                center + radius,
            ];
            let mut seen = std::collections::HashSet::new();
            bit::probe(&[width], QUERY_LIMIT, false, |row| {
                let x = row[0];
                let cached = missing != 0 && x == start + missing * unit;
                assert!(seen.insert(x) || cached);
                let parity = xs.iter().fold(false, |b, &y| b ^ (x < y));
                Ok(Some((
                    feedback::Trace::from_bit((!cached).then_some(parity)),
                    false,
                )))
            })
            .unwrap();
            if missing != 0 {
                assert!(seen.contains(&(start + missing * unit)));
            }
            assert!(seen.contains(&center));
            if missing == 443 {
                assert!(seen.contains(&(center - 1)));
            }
            for x in xs {
                assert!(
                    seen.contains(&x) && seen.contains(&(x - 1)),
                    "{width} {missing} {x}"
                );
            }
        }
    }
}

#[test]
fn one_bit_refines_thirds_on_retry_and_behind_a_shared_guard() {
    for width in [32, 64] {
        let step = 1u64 << (width - 11);
        let root = 16 * step;
        let pivot = (1u64 << (width - 2)) + root / 2;
        let max = u64::MAX >> (64 - width);
        for (a, b, center) in [
            (
                pivot - root / 8,
                pivot + root / 8,
                1202 * step + step * 37 / 128,
            ),
            (
                201 * step + step / 4,
                201 * step + step * 3 / 8,
                1201 * step + step * 25 / 32,
            ),
        ] {
            let targets = [a, b, center - step / 4096, center + step / 4096];
            for ys in [targets, targets.map(|y| max - y)] {
                let points = std::array::from_fn(|i| [0x1734_0011 + i as u64 * 0x2000_0000, ys[i]]);
                check_four_one_bit_guards(width, points, 34_816);
            }
        }
        let cut = 52 * root + root * 27 / 80;
        let ys = [cut - root / 1024, cut + root / 1024, 91 * root + 5];
        check_inner_budget(width, ys, 1_984);
        check_inner_budget(width, ys.map(|y| max - y), 1_984);
    }
}

#[test]
fn one_bit_limits_the_fine_grid_when_both_changes_are_visible() {
    check_pair_budget(32, [0x2812_3456, 0x93ab_cdef], 1_656);
    check_pair_budget(16, [0x2812, 0x93ab], 1_624);
}

#[test]
fn one_bit_cancelled_pair_keeps_the_bisection_reserve() {
    check_pair_budget(32, [0x2812_3456, 0x29ab_cdef], 34_816);
}

#[test]
fn one_bit_fine_grid_uses_distinct_cuts_on_short_words() {
    check_pair_budget(16, [0x2812, 0x29ab], 34_816);
    // After two flat grids, rounding the 31/64 cut to half a
    // 32-value cell would repeat the midpoint.
    check_pair_budget(16, [0x2812, 0x2895], 34_816);
    // Reach the final flat retry. Reusing its cuts during the fine
    // sweep would repeat an input even with rounding to 16 bits.
    let mut seen = std::collections::HashSet::new();
    bit::probe(&[16], QUERY_LIMIT, false, |row| {
        assert!(seen.insert(row[0]));
        let bit = (0x2807..0x280b).contains(&row[0]);
        Ok(Some((feedback::Trace::from_bit(Some(bit)), false)))
    })
    .unwrap();
    assert!(seen.contains(&0x2807) && seen.contains(&0x280b));
    assert!(seen.len() <= 34_816);
}

fn check_pair_budget(width: u32, points: [u64; 2], max_attempts: usize) {
    let mut counts = Vec::new();
    for limit in [4096, 4099, 12_000, QUERY_LIMIT] {
        let mut seen = std::collections::HashSet::new();
        bit::probe(&[width], limit, false, |row| {
            assert!(seen.insert(row[0]));
            let bit = (row[0] < points[0]) ^ (row[0] < points[1]);
            Ok(Some((feedback::Trace::from_bit(Some(bit)), false)))
        })
        .unwrap();
        // There is no hidden pair. Even an incomplete fine pass must
        // leave enough attempts to locate both visible changes.
        for x in points {
            assert!(seen.contains(&x) && seen.contains(&(x - 1)));
        }
        assert!(seen.len() <= limit.min(max_attempts));
        counts.push(seen.len());
    }
    assert_eq!(counts[1], counts[0] + 3);
    if max_attempts > 4096 {
        assert!(counts[3] > 4096);
    } else {
        // 352 optional landmarks and up to 160 gap splits.
        // Word edges and visible changes can save some attempts.
        assert!((504..=512).contains(&(counts[3] - counts[0])));
    }
    assert_eq!(counts[2] == counts[3], max_attempts <= 12_000);
}

#[test]
fn one_bit_confirms_an_early_shift_before_requesting_bits() {
    let rows: Vec<_> = (0..8)
        .map(|i| vec![0x1432_0000 + 4097 * i, 0xb1ab_0000 + 17 * i])
        .collect();
    let mut stats = Stats::default();
    let model = learn_with_bit(
        &rows,
        &[32; 2],
        &[0; 8],
        32,
        |r, request| {
            let shifted = r[0] >> 2;
            let label = if r[1] == shifted { r[1] } else { 0 };
            Ok((label, request.then_some(r[1] < shifted)))
        },
        Ranking::Size,
        WORK_LIMIT,
        &[],
        QUERY_LIMIT,
        &mut stats,
    )
    .unwrap();
    assert_eq!(stats.coverage.feedback_bits, 0);
    assert_eq!(stats.coverage.shift_guards, 1);
    assert_eq!(model.predict(&[72, 18]), Some(18));
    assert_eq!(model.predict(&[72, 19]), Some(0));
}

#[test]
fn one_bit_finishes_training_neighbors_while_point_slots_remain() {
    let rows: Vec<_> = (0..64)
        .map(|i| vec![0x1432_0000 + 4097 * i, 0xb1ab_0000 + 17 * i])
        .collect();
    let neighbor = [rows[63][0] + 1, rows[63][1]];
    let related = [rows[7][0], rows[7][0] >> 4];
    let points = [
        [0x2812_3456, 0x53ab_cdef],
        [0x9786_4321, 0xc864_3210],
        [0x5a65_4123, 0x9412_3456],
        [0xce43_5712, 0x1264_5432],
    ];
    for (n, late) in (1..=4).flat_map(|n| [(n, neighbor), (n, related), (n, [1 << 25, 0])]) {
        // Late contexts and powers can have label-only exceptions even
        // after one, two or three parity discoveries.
        let visible = &points[..n];
        let hidden = (n < 4).then_some(late);
        let mut seen: std::collections::HashSet<_> = rows.iter().cloned().collect();
        let mut stats = Stats::default();
        let model = learn_with_bit(
            &rows,
            &[32; 2],
            &[0; 64],
            8,
            |r, request| {
                assert!(seen.insert(r.to_vec()));
                let bit = visible
                    .iter()
                    .fold(false, |v, &[x, y]| v ^ (r[0] < x) ^ (r[0] == x && r[1] < y));
                let hit = visible.iter().chain(&hidden).any(|p| r == p);
                Ok((u64::from(hit), request.then_some(bit)))
            },
            Ranking::Size,
            WORK_LIMIT,
            &[],
            QUERY_LIMIT,
            &mut stats,
        )
        .unwrap();
        let c = stats.coverage;
        let count = n + usize::from(hidden.is_some());
        assert_eq!((c.found, c.corrections), (count, count));
        assert_eq!(c.feedback_found, n);
        assert_eq!(seen.len(), stats.queries + rows.len());
        assert_eq!(c.feedback_bits, c.feedback_queries);
        assert_eq!((c.probe_values, c.guidance_values), (0, 0));
        if hidden.is_none() {
            assert!(stats.queries - c.feedback_bits < 200);
        }
        for point in visible.iter().chain(&hidden) {
            assert_eq!(model.predict(point), Some(1));
            assert_eq!(model.predict(&[point[0] - 1, point[1]]), Some(0));
        }
    }
}

#[test]
fn one_bit_requires_the_requested_signal_and_no_others() {
    let rows = [vec![23, 47], vec![69, 34], vec![512, 401]];
    let mut stats = Stats::default();
    let err = learn_checked(
        &rows,
        &[64; 2],
        &[0; 3],
        8,
        |_| unreachable!(),
        Ranking::Size,
        WORK_LIMIT,
        Counterexamples::Bit,
        &mut stats,
    )
    .unwrap_err();
    assert!(err.contains("comparison teacher"));
    for signal in [None, Some(false)] {
        let err = learn_with_bit(
            &rows,
            &[64; 2],
            &[0; 3],
            8,
            |_, _| Ok((0, signal)),
            Ranking::Size,
            WORK_LIMIT,
            &[],
            QUERY_LIMIT,
            &mut stats,
        )
        .unwrap_err();
        assert!(err.contains("exactly one feedback bit"), "{err}");
    }
}

#[test]
fn changing_bits_cannot_override_labels_or_exhaust_the_query_budget() {
    let mut stats = Stats::default();
    let fit = learn_with_bit(
        &[vec![5, 13], vec![72, 54]],
        &[32, 32],
        &[0, 0],
        8,
        |r, request| Ok((0, request.then_some((r[0] ^ r[1]) & 1 == 0))),
        Ranking::Size,
        WORK_LIMIT,
        &[],
        QUERY_LIMIT,
        &mut stats,
    )
    .unwrap();
    let c = stats.coverage;
    assert_eq!((c.found, c.corrections, c.refits), (0, 0, 0));
    assert_eq!(fit.predict(&[u32::MAX.into(), 42]), Some(0));
    assert!((1..=4096).contains(&c.feedback_bits) && stats.queries <= QUERY_LIMIT);
}
