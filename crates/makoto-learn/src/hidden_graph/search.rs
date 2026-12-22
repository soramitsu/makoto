//! Bounded integer search using joint error over all vertices and output channels.
use super::*;

use super::readout::WEIGHTS;
use crate::length::Gate;

fn identity(rows: usize, columns: usize) -> Vec<Vec<i32>> {
    (0..rows)
        .map(|i| (0..columns).map(|j| i32::from(i == j)).collect())
        .collect()
}

fn initial(n: usize, e: usize, w: usize, depth: usize, outputs: usize) -> MultiNetwork {
    let pass = Layer {
        own: vec![vec![0; w]; w],
        incoming: identity(w, w),
        bias: vec![0; w],
    };
    MultiNetwork {
        node_weights: identity(w, n),
        edge_weights: identity(w, e),
        layers: vec![pass; depth],
        readout: vec![vec![0; w]; outputs],
        bias: vec![0; outputs],
    }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct Loss {
    squared: u64,
    max: u8,
    cost: u32,
}

type Example<'a> = (&'a Graph, &'a [Vec<u8>]);

struct Search<'a> {
    graphs: Vec<Example<'a>>,
    scope: Scope,
    scratch: Scratch,
    states: Vec<Vector>,
    labels: Vec<Vec<u8>>,
    emissions: Option<Vec<Vec<usize>>>,
    readouts: &'a [Vector],
}

impl<'a> Search<'a> {
    fn new(
        graphs: Vec<Example<'a>>,
        readouts: &'a [Vector],
        scope: Scope,
        gate: Option<Gate>,
    ) -> Self {
        let labels = (0..graphs[0].1[0].len())
            .map(|j| {
                graphs
                    .iter()
                    .flat_map(|(_, ys)| ys.iter().map(move |row| row[j]))
                    .collect()
            })
            .collect();
        Self {
            emissions: gate.map(|gate| {
                graphs
                    .iter()
                    .map(|(g, _)| {
                        g.nodes
                            .iter()
                            .enumerate()
                            .flat_map(|(i, n)| {
                                std::iter::repeat_n(i, gate.count(i64::from(n[gate.feature])))
                            })
                            .collect()
                    })
                    .collect()
            }),
            graphs,
            readouts,
            scope,
            labels,
            states: Vec::new(),
            scratch: Scratch::default(),
        }
    }

    fn evaluate(&mut self, model: &mut MultiNetwork, local: bool) -> Loss {
        self.states.clear();
        for (i, (g, _)) in self.graphs.iter().enumerate() {
            let rows = self.scratch.run(g, model, self.scope);
            if let Some(selected) = &self.emissions {
                self.states.extend(selected[i].iter().map(|&j| rows[j]));
            } else {
                self.states.extend_from_slice(rows);
            }
        }
        let width = model.node_weights.len();
        let mut loss = Loss {
            squared: 0,
            max: 0,
            cost: 0,
        };
        for ((row, bias), labels) in model
            .readout
            .iter_mut()
            .zip(&mut model.bias)
            .zip(&self.labels)
        {
            let mut nearby = [[0; MAX_WIDTH]; 1 + 4 * MAX_WIDTH];
            let choices = if local && width > 2 {
                nearby[0][..width].copy_from_slice(row);
                let mut count = 1;
                for i in 0..width {
                    for w in WEIGHTS {
                        if w != row[i] {
                            nearby[count] = nearby[0];
                            nearby[count][i] = w;
                            count += 1;
                        }
                    }
                }
                nearby[..count].sort_unstable_by_key(|w| readout::cost(w, 0));
                &nearby[..count]
            } else {
                self.readouts
            };
            let (w, b, sse, max) = fit_head(&self.states, labels, choices);
            row.copy_from_slice(&w[..width]);
            *bias = b;
            loss.squared += sse;
            loss.max = loss.max.max(max);
            loss.cost += readout::cost(&w, b);
        }
        loss
    }
}

impl Search<'_> {
    // Explore projections, cross-channel connections, self connections
    // and thresholds, keeping only strict improvements in the fitted head.
    fn refine(&mut self, model: &mut MultiNetwork, loss: &mut Loss) {
        let width = model.node_weights.len();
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
        // All-node fits score every vertex once per readout, even on a
        // sparse graph. Bound refinement by both operations. Full scoring
        // still covers every label and every output after refinement.
        let work = if self.scope == Scope::Nodes {
            steps * volume + self.states.len() * self.labels.len() * (1 + 4 * width)
        } else {
            steps * volume
        };
        let mut remaining = (1 << 23) / work;
        for _ in 0..2 {
            let before = *loss;
            let mut change =
                |slot: &dyn Fn(&mut MultiNetwork) -> &mut i32, value: i32, relative: bool| {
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
                    let mut previous = [[0; MAX_WIDTH]; MAX_OUTPUTS];
                    let mut bias = [0; MAX_OUTPUTS];
                    for (dst, src) in previous.iter_mut().zip(&model.readout) {
                        dst[..width].copy_from_slice(src);
                    }
                    let outputs = model.bias.len();
                    bias[..outputs].copy_from_slice(&model.bias);
                    *slot(model) = value;
                    let score = self.evaluate(model, true);
                    if score < *loss {
                        *loss = score;
                    } else {
                        *slot(model) = old;
                        model.bias.copy_from_slice(&bias[..outputs]);
                        for (dst, src) in model.readout.iter_mut().zip(previous) {
                            dst.copy_from_slice(&src[..width]);
                        }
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

    fn depth(&mut self, initial: MultiNetwork, previous: Option<&MultiNetwork>) -> MultiNetwork {
        let w = initial.node_weights.len();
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
        let gated = self.emissions.is_some();
        let mut consider = |mut trial: MultiNetwork| {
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
        if gated {
            let mut local = initial.clone();
            for l in &mut local.layers {
                l.own = identity(w, w);
                l.incoming = vec![vec![0; w]; w];
            }
            consider(local);
        }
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
    if labels.len() != graphs.len()
        || labels.len() > 4096
        || labels.iter().any(|v| !(0..=255).contains(v))
    {
        return Err("expected one byte label per graph".into());
    }
    let labels = labels
        .iter()
        .map(|&y| vec![vec![y as u8]])
        .collect::<Vec<_>>();
    Ok(fit_multi(
        graphs,
        &labels,
        node_width,
        edge_width,
        max_hops,
        width,
        Scope::Root,
    )?
    .into_iter()
    .map(|mut m| Network {
        node_weights: m.node_weights,
        edge_weights: m.edge_weights,
        layers: m.layers,
        readout: m.readout.remove(0),
        bias: m.bias[0],
    })
    .collect())
}

/// Learn a single network with one to eight readouts. Labels are arranged
/// by graph, then by vertex (one row for Root), then by output channel.
/// Every proposed layer is scored against all heads using one propagation.
pub fn fit_multi(
    graphs: &[Graph],
    labels: &[Vec<Vec<u8>>],
    node_width: usize,
    edge_width: usize,
    max_hops: usize,
    width: usize,
    scope: Scope,
) -> Result<Vec<MultiNetwork>, String> {
    train(
        graphs,
        labels,
        (node_width, edge_width),
        max_hops,
        width,
        scope,
        None,
    )
}

pub(crate) fn fit_gated(
    graphs: &[Graph],
    labels: &[Vec<Vec<u8>>],
    channels: (usize, usize),
    max_hops: usize,
    width: usize,
    gate: Gate,
    outputs: usize,
) -> Result<Vec<MultiNetwork>, String> {
    train(
        graphs,
        labels,
        channels,
        max_hops,
        width,
        Scope::Nodes,
        Some((gate, outputs)),
    )
}

fn train(
    graphs: &[Graph],
    labels: &[Vec<Vec<u8>>],
    (node_width, edge_width): (usize, usize),
    max_hops: usize,
    width: usize,
    scope: Scope,
    gated: Option<(Gate, usize)>,
) -> Result<Vec<MultiNetwork>, String> {
    if !(1..=MAX_WIDTH).contains(&width) {
        return Err("expected 1..=4 hidden channels".into());
    }
    let outputs = gated.map_or_else(
        || labels.first().and_then(|ys| ys.first()).map_or(0, Vec::len),
        |(_, channels)| channels,
    );
    let gate = gated.map(|(g, _)| g);
    if !(1..=MAX_CHANNELS).contains(&node_width) || edge_width > MAX_CHANNELS {
        return Err("expected 1..=8 node channels and 0..=8 edge channels".into());
    }
    if !(1..=MAX_HOPS).contains(&max_hops) {
        return Err(format!("graph fitting needs 1..={MAX_HOPS} hops"));
    }
    if !(1..=4096).contains(&graphs.len())
        || labels.len() != graphs.len()
        || !(1..=MAX_OUTPUTS).contains(&outputs)
        || graphs.iter().zip(labels).any(|(g, ys)| {
            !g.valid(node_width, edge_width)
                || ys.len()
                    != if let Some(gate) = gate {
                        g.nodes
                            .iter()
                            .map(|n| gate.count(i64::from(n[gate.feature])))
                            .sum()
                    } else if scope == Scope::Root {
                        1
                    } else {
                        g.nodes.len()
                    }
                || ys.iter().any(|y| y.len() != outputs)
        })
    {
        return Err(
            "expected 1..=4096 valid graphs with matching vertex rows and 1..=8 byte outputs"
                .into(),
        );
    }
    let mut all: Vec<_> = graphs
        .iter()
        .zip(labels)
        // A graph with no emitted rows has no readout observations.
        // Its length was still checked against the selected gate above.
        .filter(|(_, y)| !y.is_empty())
        .map(|(g, y)| (g, y.as_slice()))
        .collect();
    if all.is_empty() {
        return Ok(vec![initial(node_width, edge_width, width, 1, outputs)]);
    }
    let heads = readouts(width);
    all.sort_by_key(|(_, ys)| ys[0][0]);
    let len = all.len();
    let mut full = Search::new(all, &heads, scope, gate);
    fn compact(graph: &Graph, hops: usize, scope: Scope) -> std::borrow::Cow<'_, Graph> {
        if scope == Scope::Root {
            graph.compact(hops)
        } else {
            std::borrow::Cow::Borrowed(graph)
        }
    }
    // Remove components outside the maximum radius once. At shallower
    // depths the compact graph also reveals indistinguishable roots.
    let count = len.min(128);
    let visible = indices(len, count)
        .map(|i| {
            let (graph, y) = full.graphs[i];
            (compact(graph, max_hops, scope), y)
        })
        .collect::<Vec<_>>();
    let mut out = vec![];
    for depth in 1..=max_hops {
        let examples = visible
            .iter()
            .map(|(graph, y)| (compact(graph, depth, scope), *y))
            .collect::<Vec<_>>();
        let volume = examples
            .iter()
            .map(|(g, _)| g.nodes.len() + g.edges.len())
            .sum::<usize>();
        let size = (count * 4096 / volume).max(8).min(count);
        let sample = indices(count, size)
            .map(|i| (examples[i].0.as_ref(), examples[i].1))
            .collect();
        let mut search = Search::new(sample, &heads, scope, gate);
        let mut model = search.depth(
            initial(node_width, edge_width, width, depth, outputs),
            out.last(),
        );
        // Reuse the compact rows when every example participated. Otherwise
        // refit on the original dataset, including the unsampled examples.
        let score = if size == len {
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
