//! Reduced ordered binary decision diagrams. An input variable is one
//! bit of a live slot. Both sides share an arena and a fixed order, so
//! identical roots denote identical Boolean functions over ALL inputs.
//! Caches compare full keys. Reaching any limit aborts the proof.

use crate::LocalId;
use std::collections::HashMap;

pub(super) type Bit = usize;
pub(super) const ZERO: Bit = 0;
pub(super) const ONE: Bit = 1;
type Var = (usize, LocalId);
const MAX_NODES: usize = 65_536;
const MAX_APPLICATIONS: usize = 262_144;

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct Node {
    var: Var,
    low: Bit,
    high: Bit,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Op {
    And,
    Or,
    Xor,
}

#[derive(Default)]
pub(super) struct Bdd {
    nodes: Vec<Node>,
    unique: HashMap<Node, Bit>,
    memo: HashMap<(Op, Bit, Bit), Bit>,
}

impl Bdd {
    pub(super) fn nodes(&self) -> usize {
        self.nodes.len()
    }

    pub(super) fn variable(&mut self, local: LocalId, pos: usize) -> Option<Bit> {
        // Interleave corresponding operand bits, most significant first.
        self.node((!pos, local), ZERO, ONE)
    }

    fn node(&mut self, var: Var, low: Bit, high: Bit) -> Option<Bit> {
        if low == high {
            return Some(low);
        }
        let node = Node { var, low, high };
        if let Some(&id) = self.unique.get(&node) {
            return Some(id);
        }
        if self.nodes.len() >= MAX_NODES {
            return None;
        }
        // 0 and 1 are the terminals.
        let id = self.nodes.len() + 2;
        self.nodes.push(node);
        self.unique.insert(node, id);
        Some(id)
    }

    pub(super) fn and(&mut self, a: Bit, b: Bit) -> Option<Bit> {
        self.apply(Op::And, a, b)
    }

    pub(super) fn or(&mut self, a: Bit, b: Bit) -> Option<Bit> {
        self.apply(Op::Or, a, b)
    }

    pub(super) fn xor(&mut self, a: Bit, b: Bit) -> Option<Bit> {
        self.apply(Op::Xor, a, b)
    }

    pub(super) fn not(&mut self, a: Bit) -> Option<Bit> {
        self.xor(a, ONE)
    }

    /// Choose one entry input that satisfies the formula for every opaque
    /// helper response. Unlisted input bits are zero. The two kinds of bits
    /// may be interleaved in the diagram, so eliminate helpers before choosing
    /// any input bits.
    pub(super) fn entry_witness(
        &mut self,
        formula: Bit,
        inputs: u32,
    ) -> Option<Vec<(u32, usize, bool)>> {
        if formula == ZERO || formula > self.nodes.len() + 1 {
            return None;
        }
        let mut id = self.project(formula, inputs, true)?;

        // Every nonzero reduced subdiagram has a satisfying assignment.
        // Prefer the low edge to keep the witness deterministic and sparse.
        let mut witness = vec![];
        while id > ONE {
            let n = self.nodes[id - 2];
            if n.low == ZERO {
                let (pos, LocalId(local)) = n.var;
                witness.push((local, !pos, true));
                id = n.high;
            } else {
                id = n.low;
            }
        }
        witness.sort_unstable();
        (id == ONE).then_some(witness)
    }

    // Eliminate all variables introduced from the given coordinate on.
    // Witnesses require every reply. A summarized execution must have
    // at least one terminal representation for each incoming valuation.
    pub(super) fn project(&mut self, formula: Bit, inputs: u32, universal: bool) -> Option<Bit> {
        if formula > self.nodes.len() + 1 {
            return None;
        }
        if formula <= ONE {
            return Some(formula);
        }
        // A node is interned after its children. This lets us walk the DAG
        // in both directions without recursion, bounded by MAX_NODES.
        let mut reachable = vec![false; formula + 1];
        reachable[formula] = true;
        for id in (2..=formula).rev() {
            if reachable[id] {
                let n = self.nodes[id - 2];
                reachable[n.low] = true;
                reachable[n.high] = true;
            }
        }
        let mut projected = vec![ZERO; formula + 1];
        projected[ONE] = ONE;
        for id in 2..=formula {
            if !reachable[id] {
                continue;
            }
            let n = self.nodes[id - 2];
            let (_, LocalId(local)) = n.var;
            let (low, high) = (projected[n.low], projected[n.high]);
            projected[id] = if local < inputs {
                self.node(n.var, low, high)?
            } else {
                // The same input must work on both sides of this choice.
                if universal {
                    self.and(low, high)?
                } else {
                    self.or(low, high)?
                }
            };
        }

        Some(projected[formula])
    }

    pub(super) fn assigned(&self, mut id: Bit, bits: &[(u32, usize, bool)]) -> Option<bool> {
        while id > ONE {
            let n = self.nodes.get(id - 2)?;
            let (pos, LocalId(slot)) = n.var;
            id = if bits.binary_search(&(slot, !pos, true)).is_ok() {
                n.high
            } else {
                n.low
            };
        }
        Some(id == ONE)
    }

    fn apply(&mut self, op: Op, mut a: Bit, mut b: Bit) -> Option<Bit> {
        // Each split advances past a distinct variable in the ordered DAG,
        // so the arena bounds the number of suspended applications. Always
        // complete low before high to keep node numbering deterministic.
        struct Pending {
            key: (Op, Bit, Bit),
            var: Var,
            high: (Bit, Bit),
            low: Option<Bit>,
        }
        let mut pending = Vec::new();
        loop {
            (a, b) = (a.min(b), a.max(b));
            let key = (op, a, b);
            let result = match op {
                Op::And if a == ZERO || a == b => Some(a),
                Op::And if a == ONE => Some(b),
                Op::Or if a == ZERO || a == b => Some(b),
                Op::Or if a == ONE => Some(ONE),
                Op::Xor if a == ZERO => Some(b),
                Op::Xor if a == b => Some(ZERO),
                _ => self.memo.get(&key).copied(),
            };
            let Some(mut value) = result else {
                // Split on the first variable at either root, keeping
                // constants and operands below that variable fixed.
                let right = self.nodes[b - 2];
                let left = a.checked_sub(2).map(|i| self.nodes[i]);
                let var = left.map_or(right.var, |x| x.var.min(right.var));
                let children = |id, node: Option<Node>| match node {
                    Some(n) if n.var == var => (n.low, n.high),
                    _ => (id, id),
                };
                let (al, ah) = children(a, left);
                let (bl, bh) = children(b, Some(right));
                pending.push(Pending {
                    key,
                    var,
                    high: (ah, bh),
                    low: None,
                });
                (a, b) = (al, bl);
                continue;
            };
            loop {
                let Some(parent) = pending.last_mut() else {
                    return Some(value);
                };
                let Some(low) = parent.low else {
                    parent.low = Some(value);
                    (a, b) = parent.high;
                    break;
                };
                value = self.node(parent.var, low, value)?;
                if self.memo.len() >= MAX_APPLICATIONS {
                    return None;
                }
                self.memo.insert(parent.key, value);
                pending.pop();
            }
        }
    }
}

#[cfg(test)]
impl Bdd {
    // Concrete evaluation is useful only for differential testing.
    pub(super) fn evaluate(&self, mut id: Bit, inputs: &[u8]) -> usize {
        while id > ONE {
            let n = self.nodes[id - 2];
            let bit = (inputs[n.var.1.index()] >> !n.var.0) & 1;
            id = if bit == 0 { n.low } else { n.high };
        }
        id
    }
}

#[test]
fn apply_traverses_both_branches_without_a_host_stack_limit() {
    let mut arena = Bdd::default();
    let last = arena.variable(LocalId(4096), 0).unwrap();
    let mut conjunction = last;
    let mut disjunction = last;
    for local in (0..4096).rev() {
        let var = (!0, LocalId(local));
        conjunction = arena.node(var, ZERO, conjunction).unwrap();
        disjunction = arena.node(var, disjunction, ONE).unwrap();
    }
    let nodes = arena.nodes();
    assert_eq!(arena.and(conjunction, last), Some(conjunction));
    assert_eq!(arena.or(disjunction, last), Some(disjunction));
    assert_eq!(arena.nodes(), nodes);
    let opposite = arena.not(last).unwrap();
    assert_eq!(arena.and(conjunction, opposite), Some(ZERO));
    assert_eq!(arena.or(disjunction, opposite), Some(ONE));
}

#[test]
fn exhausted_node_budget_never_creates_an_answer() {
    let mut arena = Bdd::default();
    for i in 0..MAX_NODES {
        assert!(arena.variable(LocalId(i as u32), 0).is_some());
    }
    assert!(arena.variable(LocalId(MAX_NODES as u32), 0).is_none());
}

#[test]
fn entry_witness_rejects_improvements_depending_on_an_opaque_answer() {
    let mut arena = Bdd::default();
    let x = arena.variable(LocalId(0), 0).unwrap();
    let helper = arena.variable(LocalId(1), 3).unwrap();
    assert_eq!(arena.entry_witness(helper, 1), None);
    // Each helper response permits some input, but no single input works for both.
    let different = arena.xor(x, helper).unwrap();
    assert_eq!(arena.entry_witness(different, 1), None);
}

#[test]
fn entry_witness_intersects_interleaved_helper_branches() {
    let mut arena = Bdd::default();
    let x = arena.variable(LocalId(0), 0).unwrap();
    let y = arena.variable(LocalId(1), 7).unwrap();
    let helper = arena.variable(LocalId(2), 3).unwrap();
    let other = arena.not(helper).unwrap();
    let left = arena.and(helper, x).unwrap();
    let right = arena.and(other, y).unwrap();
    let formula = arena.or(left, right).unwrap();
    assert_eq!(
        arena.entry_witness(formula, 2),
        Some(vec![(0, 0, true), (1, 7, true)])
    );
    for reply in [0, 8] {
        assert_eq!(arena.evaluate(formula, &[1, 128, reply]), ONE);
    }
}

#[test]
fn entry_witness_distinguishes_all_zero_inputs_from_no_witness() {
    let mut arena = Bdd::default();
    assert_eq!(arena.entry_witness(ZERO, 0), None);
    assert_eq!(arena.entry_witness(ONE, 0), Some(vec![]));
    let x = arena.variable(LocalId(0), 7).unwrap();
    let helper = arena.variable(LocalId(1), 0).unwrap();
    let zero = arena.not(x).unwrap();
    let formula = arena.or(zero, helper).unwrap();
    assert_eq!(arena.entry_witness(formula, 1), Some(vec![]));
}

#[test]
fn entry_witness_walks_deep_diagrams_and_honors_node_limits() {
    let mut arena = Bdd::default();
    let x = arena.variable(LocalId(0), 1).unwrap();
    let y = arena.variable(LocalId(0), 0).unwrap();
    let guarded = arena.node((!2, LocalId(1)), x, y).unwrap();
    let mut deep = ONE;
    for local in (0..(MAX_NODES - 3) as u32).rev() {
        deep = arena.node((!0, LocalId(local)), deep, ZERO).unwrap();
    }
    assert_eq!(arena.entry_witness(deep, MAX_NODES as u32), Some(vec![]));
    // Eliminating the helper would require a new node for x AND y.
    assert_eq!(arena.entry_witness(guarded, 1), None);
}
