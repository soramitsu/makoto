//! Bounded integer search using only labels at the designated roots.
use super::*;

const WEIGHTS: [i32; 5] = [0, 1, -1, 2, -2];

fn identity(rows: usize, columns: usize) -> Vec<Vec<i32>> {
    (0..rows)
        .map(|i| (0..columns).map(|j| i32::from(i == j)).collect())
        .collect()
}

fn initial(n: usize, e: usize, w: usize, depth: usize) -> Network {
    let pass = Layer {
        own: vec![vec![0; w]; w],
        incoming: identity(w, w),
        bias: vec![0; w],
    };
    Network {
        node_weights: identity(w, n),
        edge_weights: identity(w, e),
        layers: vec![pass; depth],
        readout: vec![0; w],
        bias: 0,
    }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct Loss {
    squared: u64,
    max: u8,
    cost: u32,
}

const WORST: Loss = Loss {
    squared: u64::MAX,
    max: 255,
    cost: u32::MAX,
};

fn readouts(width: usize) -> Vec<Vector> {
    // All 5^width signed combinations, with cheap sparse readouts first.
    let mut out = Vec::new();
    for mut i in 0..5usize.pow(width as u32) {
        let mut w = [0; MAX_WIDTH];
        for x in &mut w[..width] {
            *x = WEIGHTS[i % 5];
            i /= 5;
        }
        out.push(w);
    }
    out.sort_by_key(|w| w.iter().map(|x| x.abs()).sum::<i32>());
    out
}

struct Search<'a> {
    graphs: Vec<(&'a Graph, i32)>,
    scratch: Scratch,
    roots: Vec<(Vector, i32)>,
    readouts: &'a [Vector],
}

impl<'a> Search<'a> {
    fn new(graphs: Vec<(&'a Graph, i32)>, readouts: &'a [Vector]) -> Self {
        Self {
            graphs,
            readouts,
            roots: Vec::new(),
            scratch: Scratch::default(),
        }
    }

    fn evaluate(&mut self, model: &mut Network, local: bool) -> Loss {
        self.roots.clear();
        self.roots.extend(
            self.graphs
                .iter()
                .map(|(g, y)| (self.scratch.run(g, model), *y)),
        );
        let width = model.readout.len();
        let mut best = WORST;
        let mut head = [0; MAX_WIDTH];
        let mut bias = 0;
        // One-coordinate changes number at most 17, independent of the
        // size of the full 5^width readout table.
        let mut nearby = [[0; MAX_WIDTH]; 1 + 4 * MAX_WIDTH];
        let shortlist = local && width > 2;
        let readouts = if shortlist {
            nearby[0][..width].copy_from_slice(&model.readout);
            let mut n = 1;
            for c in 0..width {
                for w in WEIGHTS {
                    if w != nearby[0][c] {
                        nearby[n] = nearby[0];
                        nearby[n][c] = w;
                        n += 1;
                    }
                }
            }
            &nearby[..n]
        } else {
            self.readouts
        };
        for w in readouts {
            // Each interior label determines the bias exactly. Endpoints
            // impose one-sided bounds. For inexact models also consider
            // zero and the mean residual over the unsaturated labels.
            let (mut lower, mut upper) = (-255, 255);
            let (mut sum, mut count) = (0, 0);
            for &(x, y) in &self.roots {
                let residual = y - dot(w, &x);
                if y > 0 {
                    lower = lower.max(residual);
                }
                if y < 255 {
                    upper = upper.min(residual);
                }
                if y > 0 && y < 255 {
                    sum += residual;
                    count += 1;
                }
            }
            let offset = if lower <= upper {
                0.clamp(lower, upper)
            } else if count > 0 {
                (sum / count).clamp(-255, 255)
            } else {
                ((lower + upper) / 2).clamp(-255, 255)
            };
            let weight = w.iter().map(|v| v.unsigned_abs()).sum::<u32>();
            for b in std::iter::once(offset).chain((offset != 0).then_some(0)) {
                let mut loss = Loss {
                    squared: 0,
                    max: 0,
                    cost: weight + b.unsigned_abs(),
                };
                for &(x, y) in &self.roots {
                    let d = (dot(w, &x) + b).clamp(0, 255).abs_diff(y) as u8;
                    loss.squared += u64::from(d).pow(2);
                    loss.max = loss.max.max(d);
                    if loss.squared > best.squared {
                        break;
                    }
                }
                if loss < best {
                    best = loss;
                    head = *w;
                    bias = b;
                }
            }
            if !shortlist && best.squared == 0 && best.cost <= weight {
                break;
            }
        }
        model.readout.copy_from_slice(&head[..width]);
        model.bias = bias;
        best
    }
}

impl Search<'_> {
    // Explore projections, cross-channel connections, self connections
    // and thresholds, keeping only strict improvements in the fitted head.
    fn refine(&mut self, model: &mut Network, loss: &mut Loss) {
        let width = model.readout.len();
        let steps = model.layers.len();
        let n = model.node_weights[0].len();
        let e = model.edge_weights[0].len();
        // Cap visits per depth on large dense neighborhoods. The first
        // propagation and final full readout are always evaluated.
        let volume = self
            .graphs
            .iter()
            .map(|(g, _)| g.nodes.len() + g.edges.len())
            .sum::<usize>();
        let mut remaining = (1 << 23) / (steps * volume);
        for _ in 0..2 {
            let before = *loss;
            let mut change =
                |slot: &dyn Fn(&mut Network) -> &mut i32, value: i32, relative: bool| {
                    if loss.squared == 0 || remaining == 0 {
                        return;
                    }
                    let old = *slot(model);
                    let value = if relative {
                        (old + value).clamp(-255, 255)
                    } else {
                        value
                    };
                    if old == value {
                        return;
                    }
                    remaining -= 1;
                    // Restore only the changed entry and its fitted head on a
                    // rejected proposal. Copying all matrices allocates per trial.
                    let mut previous = [0; MAX_WIDTH];
                    previous[..width].copy_from_slice(&model.readout);
                    let bias = model.bias;
                    *slot(model) = value;
                    let score = self.evaluate(model, true);
                    if score < *loss {
                        *loss = score;
                    } else {
                        *slot(model) = old;
                        model.bias = bias;
                        model.readout.copy_from_slice(&previous[..width]);
                    }
                };
            for k in (0..steps).rev() {
                for i in 0..width {
                    for j in 0..width {
                        for w in WEIGHTS {
                            change(&|t| &mut t.layers[k].incoming[i][j], w, false);
                            change(&|t| &mut t.layers[k].own[i][j], w, false);
                        }
                    }
                }
            }
            for i in 0..width {
                for j in 0..n {
                    for w in WEIGHTS {
                        change(&|t| &mut t.node_weights[i][j], w, false);
                    }
                }
                for j in 0..e {
                    for w in WEIGHTS {
                        change(&|t| &mut t.edge_weights[i][j], w, false);
                    }
                }
            }
            for k in 0..steps {
                for i in 0..width {
                    for delta in [128, 64, 32, 16, 8, 4, 2, 1] {
                        for d in [-delta, delta] {
                            change(&|t| &mut t.layers[k].bias[i], d, true);
                        }
                    }
                }
            }
            if *loss == before || loss.squared == 0 || remaining == 0 {
                break;
            }
        }
    }

    fn depth(&mut self, initial: Network, previous: Option<&Network>) -> Network {
        let w = initial.readout.len();
        let mut best = initial.clone();
        let mut loss = self.evaluate(&mut best, false);
        if loss.squared == 0 {
            return best;
        }
        // Duplicate neighborhoods with conflicting labels cannot admit an
        // exact fit at this depth, regardless of hidden width or weights.
        // Keep the seed competition but skip costly coordinate refinement.
        let conflict = self.graphs.iter().enumerate().any(|(i, (g, y))| {
            self.graphs[..i]
                .iter()
                .any(|(other, z)| y != z && g == other)
        });
        let mut consider = |mut trial: Network| {
            if loss.squared != 0 {
                let score = self.evaluate(&mut trial, false);
                if score < loss {
                    best = trial;
                    loss = score;
                }
            }
        };
        if let Some(prefix) = previous {
            let mut extended = prefix.clone();
            extended.layers.push(initial.layers[0].clone());
            consider(extended);
        }
        let mut residual = initial.clone();
        for l in &mut residual.layers {
            l.own = identity(w, w);
        }
        consider(residual);
        // A delay line represents successive path lengths even when
        // nodes have a single channel. Store the preceding state from
        // channel i−1 in channel i while channel zero propagates.
        let mut delay = initial.clone();
        for l in &mut delay.layers {
            for i in 1..w {
                l.own[i][i - 1] = 1;
                l.incoming[i][i] = 0;
            }
        }
        consider(delay);
        if !initial.edge_weights[0].is_empty() {
            let mut trial = initial.clone();
            for row in &mut trial.edge_weights {
                row.fill(0);
            }
            consider(trial);
            for shift in 1..w {
                let mut trial = initial.clone();
                trial.edge_weights.rotate_left(shift);
                consider(trial);
            }
        }
        if !conflict && loss.squared != 0 {
            self.refine(&mut best, &mut loss);
        }
        best
    }
}

fn indices(len: usize, count: usize) -> impl Iterator<Item = usize> {
    (0..count).map(move |i| i * (len - 1) / (count - 1).max(1))
}

/// Fit vector networks of the requested hidden width from one byte label
/// per graph. Try depths 1 through `max_hops`, stopping at an exact match.
/// Search is deterministic but incomplete. On large datasets, learn hidden
/// matrices on a stratified sample and refit the readout over every root.
/// Check all predictions against the caller's required error budget.
pub fn fit(
    graphs: &[Graph],
    labels: &[i64],
    node_width: usize,
    edge_width: usize,
    max_hops: usize,
    width: usize,
) -> Result<Vec<Network>, String> {
    if !(2..=MAX_WIDTH).contains(&width) {
        return Err(format!("expected 2..={MAX_WIDTH} hidden channels"));
    }
    if !(1..=MAX_CHANNELS).contains(&node_width) || edge_width > MAX_CHANNELS {
        return Err("expected 1..=8 node channels and 0..=8 edge channels".into());
    }
    if !(1..=MAX_HOPS).contains(&max_hops) {
        return Err(format!("graph fitting needs 1..={MAX_HOPS} hops"));
    }
    if !(1..=4096).contains(&graphs.len())
        || labels.len() != graphs.len()
        || labels.iter().any(|&y| !(0..=255).contains(&y))
        || graphs.iter().any(|g| !g.valid(node_width, edge_width))
    {
        return Err(
            "expected 1..=4096 valid rooted feature graphs with one byte label each".into(),
        );
    }
    let heads = readouts(width);
    let mut all: Vec<_> = graphs
        .iter()
        .zip(labels)
        .map(|(g, &y)| (g, y as i32))
        .collect();
    all.sort_by_key(|&(_, y)| y);
    let mut full = Search::new(all, &heads);
    // Remove components outside the maximum radius once. At shallower
    // depths the compact graph also reveals indistinguishable roots.
    let count = graphs.len().min(128);
    let visible = indices(graphs.len(), count)
        .map(|i| {
            let (graph, y) = full.graphs[i];
            (graph.compact(max_hops), y)
        })
        .collect::<Vec<_>>();
    let mut out = vec![];
    for depth in 1..=max_hops {
        let examples = visible
            .iter()
            .map(|(graph, y)| (graph.compact(depth), *y))
            .collect::<Vec<_>>();
        let volume = examples
            .iter()
            .map(|(g, _)| g.nodes.len() + g.edges.len())
            .sum::<usize>();
        let size = (count * 4096 / volume).max(8).min(count);
        let sample = indices(count, size)
            .map(|i| (examples[i].0.as_ref(), examples[i].1))
            .collect();
        let mut search = Search::new(sample, &heads);
        let mut model = search.depth(initial(node_width, edge_width, width, depth), out.last());
        // Reuse the compact rows when every example participated. Otherwise
        // refit on the original dataset, including the unsampled examples.
        let score = if size == graphs.len() {
            search.evaluate(&mut model, false)
        } else {
            full.evaluate(&mut model, false)
        };
        out.push(model);
        if score.squared == 0 {
            break;
        }
    }
    Ok(out)
}
