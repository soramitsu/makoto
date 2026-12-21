//! F126. Freeze these byte-grid cases before running either probe policy.
//! Score the 32 ordinary cases separately from the four thin bands.

use super::Grid;

// Each family crosses whole and off-axis radii with intact and clipped
// outer boundaries. No case in the panel shares a center with F125.
const FAMILIES: [(&str, u32, usize); 8] = [
    ("fresh_disk2", 2, 1),
    ("fresh_disk4", 4, 1),
    ("fresh_ring2", 2, 2),
    ("fresh_ring4", 4, 2),
    ("fresh_ring6", 6, 2),
    ("fresh_shells2", 2, 3),
    ("fresh_shells4", 4, 3),
    ("fresh_shells6", 6, 3),
];

// Unequal spacing. Keep the outermost n entries for an n-cut teacher.
const RADII: [[i64; 3]; 8] = [
    [17, 44, 65],
    [20, 47, 70],
    [25, 50, 74],
    [29, 53, 79],
    [23, 49, 82],
    [31, 59, 86],
    [35, 64, 91],
    [32, 61, 95],
];

fn case(grid: &Grid, family: &str, block: usize, id: usize, p: u32, radii: &[i64]) {
    let j = (4 * block + id) as i64;
    let mut h = 98 + (43 * j + 11) % 60;
    let mut k = 98 + (23 * j + 7) % 60;
    if id >= 2 {
        // Cross exactly one side. Even the largest outer radius, including
        // its off-axis displacement, is less than 98.
        let edge = 24 + (17 * j + 11) % 31;
        match (block + id) % 4 {
            0 => h = edge,
            1 => k = edge,
            2 => h = 255 - edge,
            _ => k = 255 - edge,
        }
    }
    let b = if id % 2 == 1 {
        [7, 10, 13, 16][(block + id / 2) % 4]
    } else {
        0i64
    };
    let cuts: Vec<_> = radii.iter().map(|r| r.pow(p) + b.pow(p)).collect();
    // Neither coordinate of an off-axis boundary point is divisible by
    // three. Its score is 2 mod 3, impossible for any even power.
    assert!(b == 0 || cuts.iter().all(|z| z % 3 == 2));
    let flipped = (block + id % 2 + id / 2) % 2 == 1;
    grid.check(family, id, |x, y| {
        let score = (x - h).pow(p) + (y - k).pow(p);
        (cuts.partition_point(|&z| z < score) % 2 == 1) ^ flipped
    });
}

pub(super) fn run(grid: &Grid) {
    for (block, (family, p, n)) in FAMILIES.into_iter().enumerate() {
        for id in 0..4 {
            let radii = &RADII[(block + 3 * id) % RADII.len()];
            case(grid, family, block, id, p, &radii[3 - n..]);
        }
    }
    // Separate stress cases with radial coordinates one to four units apart.
    let stress = [(2, 68), (4, 76), (6, 85), (2, 92)];
    for (id, (p, r)) in stress.into_iter().enumerate() {
        case(grid, "thin", FAMILIES.len(), id, p, &[r - 1 - id as i64, r]);
    }
}
