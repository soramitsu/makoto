//! Construct an acyclic network from observations without trying model families.
//! A local function is a complete table of measured answers. A hidden wire
//! exists when two distinct response patterns suffice to describe a subset
//! of its pins. All result positions share one pool of tables and nodes.
mod emit;
mod support;

use crate::bit_tree::{self, Bit};
use std::collections::BTreeSet;

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub enum Wire {
    Input(Bit),
    Value(bool),
    Node(usize),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Node {
    pub table: usize,
    pub pins: Vec<Wire>,
}

#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct Graph {
    tables: Vec<Vec<bool>>,
    nodes: Vec<Node>,
    outputs: Vec<Wire>,
    parent_counts: Vec<usize>,
}

impl Graph {
    /// Table address bit i is the value on pin i. Nodes are topologically
    /// ordered. The first output wire carries the least significant bit.
    pub fn tables(&self) -> &[Vec<bool>] {
        &self.tables
    }
    pub fn nodes(&self) -> &[Node] {
        &self.nodes
    }
    pub fn outputs(&self) -> &[Wire] {
        &self.outputs
    }
    pub fn parent_counts(&self) -> &[usize] {
        &self.parent_counts
    }

    pub fn active(&self) -> BTreeSet<Bit> {
        self.outputs
            .iter()
            .chain(self.nodes.iter().flat_map(|n| &n.pins))
            .filter_map(|w| match w {
                Wire::Input(b) => Some(*b),
                _ => None,
            })
            .collect()
    }

    pub fn depth(&self) -> usize {
        let mut depths = Vec::new();
        for n in &self.nodes {
            let below = n
                .pins
                .iter()
                .filter_map(|pin| match *pin {
                    Wire::Node(i) => Some(depths[i]),
                    _ => None,
                })
                .max()
                .unwrap_or(0);
            depths.push(below + 1);
        }
        depths.into_iter().max().unwrap_or(0)
    }

    pub fn predict(&self, row: &[u64]) -> Option<u64> {
        let mut values = Vec::with_capacity(self.nodes.len());
        let read = |wire: Wire, values: &[bool]| match wire {
            Wire::Input(b) => Some(row.get(b.column)?.checked_shr(b.bit)? & 1 != 0),
            Wire::Value(v) => Some(v),
            Wire::Node(index) => values.get(index).copied(),
        };
        for node in &self.nodes {
            let mut index = 0;
            for (i, &pin) in node.pins.iter().enumerate() {
                index |= usize::from(read(pin, &values)?) << i;
            }
            values.push(self.tables[node.table][index]);
        }
        let mut result = 0;
        for (i, &pin) in self.outputs.iter().enumerate() {
            result |= u64::from(read(pin, &values)?) << i;
        }
        Some(result)
    }

    // Assign a common pin order to equal maps even when the declaration
    // order changes. Ties retain their order and may miss some sharing.
    fn intern(&mut self, pins: Vec<Wire>, table: Vec<bool>) -> Wire {
        let mut order: Vec<_> = (0..pins.len()).collect();
        order.sort_by_cached_key(|&i| {
            std::cmp::Reverse(
                table
                    .iter()
                    .enumerate()
                    .filter(|(j, v)| **v && (j >> i) & 1 != 0)
                    .count(),
            )
        });
        let remapped: Vec<_> = (0..table.len())
            .map(|x| {
                let y = order
                    .iter()
                    .enumerate()
                    .fold(0, |acc, (i, &j)| acc | ((x >> i) & 1) << j);
                table[y]
            })
            .collect();
        let table = self
            .tables
            .iter()
            .position(|t| t == &remapped)
            .unwrap_or_else(|| {
                self.tables.push(remapped);
                self.tables.len() - 1
            });
        let node = Node {
            table,
            pins: order.iter().map(|&i| pins[i]).collect(),
        };
        Wire::Node(
            self.nodes
                .iter()
                .position(|n| n == &node)
                .unwrap_or_else(|| {
                    self.nodes.push(node);
                    self.nodes.len() - 1
                }),
        )
    }

    fn build(&mut self, pins: Vec<Wire>, table: Vec<bool>) -> Wire {
        if pins.is_empty() {
            return Wire::Value(table[0]);
        }
        if table == [false, true] {
            return pins[0];
        }
        if let Some(factor) = factor(&table) {
            let (mut inner, mut outer) = (Vec::new(), Vec::new());
            for (i, pin) in pins.into_iter().enumerate() {
                if (factor.mask >> i) & 1 != 0 {
                    inner.push(pin);
                } else {
                    outer.push(pin);
                }
            }
            outer.push(self.build(inner, factor.inner));
            self.build(outer, factor.outer)
        } else {
            self.intern(pins, table)
        }
    }
}

struct Factor {
    mask: usize,
    inner: Vec<bool>,
    outer: Vec<bool>,
}

// Insert the bits of x at the set positions of mask.
fn scatter(mut x: usize, mut mask: usize) -> usize {
    let mut y = 0;
    while mask > 0 {
        y |= (x & 1) << mask.trailing_zeros();
        mask &= mask - 1;
        x >>= 1;
    }
    y
}

// Search proper, nontrivial bipartitions in order of total local table
// size. Each factor strictly reduces maximum arity. Three pins can split
// into two pairs at equal storage cost. Irreducible maps remain intact.
fn factor(table: &[bool]) -> Option<Factor> {
    let all = table.len() - 1;
    let mut masks: Vec<_> = (1..all).filter(|m| m.count_ones() >= 2).collect();
    masks.sort_by_cached_key(|m| {
        let n = 1usize << m.count_ones();
        n + 2 * table.len() / n
    });
    'partition: for mask in masks {
        let n = 1usize << mask.count_ones();
        let columns: Vec<_> = (0..table.len() / n)
            .map(|j| scatter(j, all ^ mask))
            .collect();
        let mut inner = Vec::with_capacity(n);
        let mut second = None;
        for i in 0..n {
            let row = scatter(i, mask);
            let equal = |a| columns.iter().all(|&c| table[row | c] == table[a | c]);
            if equal(0) {
                inner.push(false);
            } else if equal(*second.get_or_insert(row)) {
                inner.push(true);
            } else {
                continue 'partition;
            }
        }
        if let Some(other) = second {
            let outer = [0, other]
                .into_iter()
                .flat_map(|r| columns.iter().map(move |&c| table[r | c]))
                .collect();
            return Some(Factor { mask, inner, outer });
        }
    }
    None
}

/// Discover the wires and local functions of one multi-output graph.
/// No teacher, field names, candidate operations or template library enter.
pub fn learn(
    rows: &[Vec<u64>],
    widths: &[u32],
    labels: &[u64],
    output_width: u32,
) -> Result<Graph, String> {
    bit_tree::check(rows, widths, labels, output_width)?;
    let parents = support::infer(rows, widths, labels, output_width)?;
    let mut graph = Graph::default();
    for (bit, sources) in parents.into_iter().enumerate() {
        let mut table = vec![false; 1 << sources.len()];
        // infer has checked that every address is observed and unambiguous.
        for (row, &y) in rows.iter().zip(labels) {
            let mut index = 0;
            for (j, b) in sources.iter().enumerate() {
                index |= (((row[b.column] >> b.bit) & 1) as usize) << j;
            }
            table[index] = (y >> bit) & 1 != 0;
        }
        graph.parent_counts.push(sources.len());
        let wire = graph.build(sources.into_iter().map(Wire::Input).collect(), table);
        graph.outputs.push(wire);
    }
    if rows
        .iter()
        .zip(labels)
        .any(|(x, &y)| graph.predict(x) != Some(y))
    {
        return Err("discovered network failed observation replay".into());
    }
    Ok(graph)
}

#[cfg(test)]
mod tests;
