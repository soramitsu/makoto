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
