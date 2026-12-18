//! Local truth tables for straight-line integer masks. All bits in a word
//! undergo the same Boolean operation, so six independent inputs fit in a
//! single u64, even when the source type is u128. The table is an exact
//! equivalence test, never a hash or a sample of runtime values.
use super::Function;
use crate::target::Target;
use crate::walk::{inputs, walk};
use crate::{integer, GenResult};
use makoto_core::{
    BinOp, Func, IntTy, LocalId, Operand, ParamMode, Rvalue, Stmt, StmtKind, Ty, UnOp,
};

const INPUTS: [u64; 6] = [
    0xaaaa_aaaa_aaaa_aaaa,
    0xcccc_cccc_cccc_cccc,
    0xf0f0_f0f0_f0f0_f0f0,
    0xff00_ff00_ff00_ff00,
    0xffff_0000_ffff_0000,
    0xffff_ffff_0000_0000,
];
const OPS: [BinOp; 3] = [BinOp::BitAnd, BinOp::BitOr, BinOp::BitXor];

fn apply(op: BinOp, a: u64, b: u64) -> u64 {
    match op {
        BinOp::BitAnd => a & b,
        BinOp::BitOr => a | b,
        BinOp::BitXor => a ^ b,
        _ => unreachable!("only bitwise operations"),
    }
}

// The largest replacement is a six-leaf tree with a final NOT. Retain
// one more operation to distinguish an actual saving from a tie.
const COST_LIMIT: u8 = INPUTS.len() as u8 + 1;

#[derive(Clone, Copy, Debug, Default)]
struct Cost {
    ops: u8,
    depth: u8,
    // Sethi-Ullman register estimate for the expression tree, in values.
    registers: u8,
    shared: bool,
}

impl Cost {
    const LEAF: Self = Self {
        ops: 0,
        depth: 0,
        registers: 1,
        shared: false,
    };

    fn inverted(self) -> Self {
        Self {
            ops: (self.ops + 1).min(COST_LIMIT),
            depth: self.depth + 1,
            ..self
        }
    }

    fn combine(self, other: Self) -> Self {
        // Evaluate the larger subtree first. Two equal subtrees need
        // one extra live result while the second subtree is evaluated.
        Self {
            ops: (self.ops + other.ops + 1).min(COST_LIMIT),
            depth: self.depth.max(other.depth) + 1,
            registers: self.registers.max(other.registers)
                + u8::from(self.registers == other.registers),
            shared: self.shared || other.shared,
        }
    }

    fn improves(self, old: Self, target: Target) -> bool {
        self.ops < old.ops
            || (target != Target::Portable
                && !old.shared
                && self.ops == old.ops
                && self.depth < old.depth
                && self.registers <= 3
                && self.registers <= old.registers + 1)
    }
}

#[derive(Clone, Copy)]
struct Value {
    id: LocalId,
    bits: u64,
    // Count only operations we can expect to remove if this value is replaced.
    cost: Cost,
}

#[derive(Default)]
pub(super) struct Window {
    ty: Option<IntTy>,
    inputs: Vec<LocalId>,
    values: Vec<Value>,
}

// Each step writes its result to the first slot. Read-once trees need at
// most five operations. A three-input select or majority reuses one leaf.
#[derive(Debug, Clone, Copy)]
struct Formula {
    steps: [(u8, BinOp, u8); INPUTS.len() - 1],
    len: u8,
}

impl Formula {
    fn fold<T: Default>(
        self,
        mut slots: [T; INPUTS.len()],
        mut op: impl FnMut(BinOp, &T, &T) -> T,
    ) -> T {
        let mut last = 0;
        for &(a, operator, b) in &self.steps[..usize::from(self.len)] {
            last = usize::from(a);
            slots[last] = op(operator, &slots[last], &slots[usize::from(b)]);
        }
        std::mem::take(&mut slots[last])
    }

    fn matches(self, bits: u64) -> bool {
        self.fold(INPUTS, |op, &a, &b| apply(op, a, b)) == bits
    }

    fn cost(self) -> Cost {
        self.fold([Cost::LEAF; INPUTS.len()], |_, a, b| a.combine(*b))
    }

    // Pair neighbours at each level of an associative reduction. The
    // leaves need not be contiguous in the six-input window. Recheck
    // the whole table before accepting even this restricted rewrite.
    fn balanced(self, bits: u64, mut live: u8, target: Target) -> Self {
        let op = self.steps[0].1;
        if live.count_ones() < 4
            || self.steps[..usize::from(self.len)]
                .iter()
                .any(|s| s.1 != op)
        {
            return self;
        }
        let mut tree = Self { len: 0, ..self };
        while live.count_ones() > 1 {
            let mut level = std::mem::take(&mut live);
            while level != 0 {
                let a = level.trailing_zeros() as u8;
                level &= level - 1;
                live |= 1 << a;
                if level != 0 {
                    let b = level.trailing_zeros() as u8;
                    level &= level - 1;
                    tree.steps[usize::from(tree.len)] = (a, op, b);
                    tree.len += 1;
                }
            }
        }
        if tree.matches(bits) && tree.cost().improves(self.cost(), target) {
            tree
        } else {
            self
        }
    }

    // A select and a majority cannot be factored into a read-once tree.
    // Try all six orders for x = ((x ^ z) & y) ^ z, then the symmetric
    // majority x = ((x ^ z) & (y ^ z)) ^ z. Only z is read repeatedly.
    fn three_inputs(
        bits: u64,
        live: u8,
        budget: u8,
        invert: bool,
        arm: bool,
    ) -> Option<Replacement> {
        use BinOp::{BitAnd, BitXor};
        if live.count_ones() != 3 || budget < 3 {
            return None;
        }
        let mut indices = (0..INPUTS.len() as u8).filter(|i| live & (1 << i) != 0);
        let (a, b, c) = (indices.next()?, indices.next()?, indices.next()?);
        let mut plan = Self {
            steps: [(0, BitAnd, 0); INPUTS.len() - 1],
            len: 3,
        };
        for (y, p, q) in [(a, b, c), (b, c, a), (c, a, b)] {
            for (x, z) in [(p, q), (q, p)] {
                // ARM64 can issue AND and BIC independently before ORR.
                // Test that precise form, including its complemented operand.
                if arm && !invert {
                    let [yes, mask, no] = [x, y, z].map(|i| INPUTS[usize::from(i)]);
                    if (yes & mask) | (no & !mask) == bits {
                        return Some(Replacement::ArmSelect {
                            yes: x,
                            mask: y,
                            no: z,
                        });
                    }
                }
                plan.steps[..3].copy_from_slice(&[(x, BitXor, z), (x, BitAnd, y), (x, BitXor, z)]);
                if plan.matches(bits) {
                    return Some(Replacement::Binary {
                        formula: plan,
                        invert,
                    });
                }
            }
        }
        if budget < 4 {
            return None;
        }
        plan.len = 4;
        plan.steps[..4].copy_from_slice(&[
            (a, BitXor, b),
            (c, BitXor, b),
            (a, BitAnd, c),
            (a, BitXor, b),
        ]);
        plan.matches(bits).then_some(Replacement::Binary {
            formula: plan,
            invert,
        })
    }

    // Look for siblings in a read-once formula. In every assignment of
    // the *other* inputs, f(0,1) and f(1,0) must agree. If that column
    // also equals f(0,0), the pair factors through AND. Equality with
    // f(1,1) gives OR. If only the equal pairs agree, use XOR.
    fn merge(table: u64, i: usize, j: usize) -> Option<(BinOp, u64)> {
        let rows = !(INPUTS[i] | INPUTS[j]);
        let a = 1 << i;
        let b = 1 << j;
        let mixed = (table >> a) & rows;
        if mixed != (table >> b) & rows {
            return None;
        }
        let zero = table & rows;
        let both = (table >> (a + b)) & rows;
        let (op, one) = if mixed == zero {
            (BinOp::BitAnd, both)
        } else if mixed == both {
            (BinOp::BitOr, both)
        } else if zero == both {
            (BinOp::BitXor, mixed)
        } else {
            return None;
        };
        // Index the reduced table by the result of i op j in slot i.
        // Replicate it over both values of the now-unused slot j.
        let half = zero | (one << a);
        Some((op, half | (half << b)))
    }

    fn factor(bits: u64, mut live: u8) -> Option<Self> {
        let mut table = bits;
        let mut formula = Self {
            steps: [(0, BinOp::BitAnd, 0); INPUTS.len() - 1],
            len: 0,
        };
        // No backtracking. At most 15+10+6+3+1 pair checks in total.
        'reduce: while live.count_ones() > 1 {
            for i in 0..INPUTS.len() {
                if live & (1 << i) == 0 {
                    continue;
                }
                for j in i + 1..INPUTS.len() {
                    if live & (1 << j) == 0 {
                        continue;
                    }
                    if let Some((op, reduced)) = Self::merge(table, i, j) {
                        formula.steps[usize::from(formula.len)] = (i as u8, op, j as u8);
                        formula.len += 1;
                        table = reduced;
                        live &= !(1 << j);
                        continue 'reduce;
                    }
                }
            }
            return None;
        }
        // Check the complete formula on the original inputs. In particular,
        // a final negated variable cannot be represented by these operators.
        formula.matches(bits).then_some(formula)
    }
}

#[derive(Debug, Clone, Copy)]
enum Replacement {
    Zero,
    Ones,
    Copy(LocalId),
    Not(LocalId),
    ArmSelect { yes: u8, mask: u8, no: u8 },
    Binary { formula: Formula, invert: bool },
}

impl Replacement {
    fn cost(self) -> Cost {
        match self {
            Self::Zero | Self::Ones | Self::Copy(_) => Cost::LEAF,
            Self::Not(_) => Cost::LEAF.inverted(),
            Self::ArmSelect { .. } => {
                let pair = Cost::LEAF.combine(Cost::LEAF);
                pair.combine(pair)
            }
            Self::Binary { formula, invert } => {
                let cost = formula.cost();
                if invert {
                    cost.inverted()
                } else {
                    cost
                }
            }
        }
    }
}

// Lazily computed once per function. A multiply-used intermediate will
// generally survive even if one of its consumers is simplified.
fn use_counts(f: &Func) -> Vec<u8> {
    let mut counts = vec![0u8; f.locals.len()];
    if let Some(body) = &f.body {
        walk(body, &mut |stmt, _| {
            inputs(stmt, |id, _| {
                counts[id.index()] = counts[id.index()].saturating_add(1);
            });
            Some(())
        });
    }
    counts
}

impl Window {
    fn clear(&mut self) {
        self.inputs.clear();
        self.values.clear();
        self.ty = None;
    }

    fn read(&mut self, f: &Func, id: LocalId) -> Option<Value> {
        if let Some(v) = self.values.iter().find(|v| v.id == id) {
            return Some(*v);
        }
        // Only direct integer slots. In particular, never introduce a read
        // through a reference or re-read a projected place.
        let local = f.locals.get(id.index())?;
        if local.ghost
            || local.ty != Ty::Int(self.ty?)
            || f.params
                .get(id.index())
                .is_some_and(|p| p.mode != ParamMode::Value)
        {
            return None;
        }
        let bits = *INPUTS.get(self.inputs.len())?;
        self.inputs.push(id);
        let value = Value {
            id,
            bits,
            cost: Cost::LEAF,
        };
        self.values.push(value);
        Some(value)
    }

    // Return None for every barrier, including a seventh independent input.
    // The next operation can still consume the materialized result as a leaf.
    fn evaluate(&mut self, f: &Func, stmt: &Stmt) -> Option<Value> {
        let StmtKind::Let { dst, rv } = &stmt.kind else {
            return None;
        };
        let local = f.locals.get(dst.index())?;
        let Ty::Int(ty) = local.ty else { return None };
        if local.ghost || dst.index() < f.params.len() {
            return None;
        }
        if self.ty != Some(ty) || self.values.len() >= 32 {
            self.clear();
            self.ty = Some(ty);
        }
        let (bits, cost) = match rv {
            Rvalue::Unary {
                op: UnOp::BitNot,
                arg: Operand::Copy(id),
            } => {
                let a = self.read(f, *id)?;
                (!a.bits, a.cost.inverted())
            }
            Rvalue::Binary {
                op,
                lhs: Operand::Copy(x),
                rhs: Operand::Copy(y),
            } if OPS.contains(op) => {
                let a = self.read(f, *x)?;
                let b = self.read(f, *y)?;
                (apply(*op, a.bits, b.bits), a.cost.combine(b.cost))
            }
            _ => return None,
        };
        if self.values.iter().any(|v| v.id == *dst) {
            return None;
        }
        Some(Value {
            id: *dst,
            bits,
            cost,
        })
    }

    fn cheaper(&self, v: Value, target: Target) -> Option<Replacement> {
        use Replacement::*;
        if v.bits == 0 {
            return Some(Zero);
        }
        if v.bits == u64::MAX {
            return Some(Ones);
        }
        if let Some(prev) = self.values.iter().find(|u| u.bits == v.bits) {
            return Some(Copy(prev.id));
        }
        if v.cost.ops < 2 {
            return None;
        }

        // An input is live iff flipping it can change the truth table.
        let mut live = 0u8;
        for (i, stripe) in INPUTS.iter().take(self.inputs.len()).enumerate() {
            let difference = v.bits ^ (v.bits >> (1 << i));
            if difference & !stripe != 0 {
                live |= 1 << i;
            }
        }
        if live.count_ones() == 1 {
            let i = live.trailing_zeros() as usize;
            return (v.bits == !INPUTS[i]).then_some(Not(self.inputs[i]));
        }
        // AND, OR and XOR all map the all-zero row to zero. If that row
        // is one, factor the complement and charge for one final NOT.
        let invert = v.bits & 1 != 0;
        let bits = if invert { !v.bits } else { v.bits };
        let arm = target == Target::Arm64 && self.ty.is_some_and(|ty| !ty.is_wide());
        let schedule = target != Target::Portable
            && !v.cost.shared
            && v.cost.depth >= 3
            && (live.count_ones() >= 4 || (arm && live.count_ones() == 3));
        let budget = v.cost.ops - u8::from(!schedule) - u8::from(invert);
        // Connecting n independent inputs costs at least n-1 operations.
        if live == 0 || live.count_ones() > u32::from(budget) + 1 {
            return None;
        }
        let candidate = if let Some(mut formula) = Formula::factor(bits, live) {
            if target != Target::Portable {
                formula = formula.balanced(bits, live, target);
            }
            Binary { formula, invert }
        } else {
            Formula::three_inputs(bits, live, budget, invert, arm)?
        };
        candidate
            .cost()
            .improves(v.cost, target)
            .then_some(candidate)
    }

    pub(super) fn emit(&mut self, f: &mut Function<'_, '_>, stmt: &Stmt) -> GenResult<bool> {
        let Some(mut value) = self.evaluate(f.func, stmt) else {
            self.clear();
            return Ok(false);
        };
        let replacement = self.cheaper(value, f.target);
        let uses = f.mask_uses.get_or_insert_with(|| use_counts(f.func));
        if uses[value.id.index()] > 1 {
            value.cost = Cost {
                shared: true,
                ..Cost::LEAF
            };
        } else if let Some(expr) = replacement {
            value.cost = expr.cost();
        }
        self.values.push(value);
        let Some(replacement) = replacement else {
            return Ok(false);
        };
        let ty = self.ty.expect("integer mask");
        let slot = |id| f.slot(id, stmt.span).map(|(_, name)| name);
        let expr = match replacement {
            Replacement::Zero => "0".into(),
            Replacement::Ones => integer::bit_not(ty, "0").value,
            Replacement::Copy(id) => slot(id)?,
            Replacement::Not(id) => integer::bit_not(ty, &slot(id)?).value,
            Replacement::ArmSelect { yes, mask, no } => {
                let input = |i: u8| slot(self.inputs[usize::from(i)]);
                let m = input(mask)?;
                let left = integer::binary(BinOp::BitAnd, ty, &input(yes)?, &m).value;
                let right = integer::binary(
                    BinOp::BitAnd,
                    ty,
                    &input(no)?,
                    &integer::bit_not(ty, &m).value,
                )
                .value;
                integer::binary(BinOp::BitOr, ty, &left, &right).value
            }
            Replacement::Binary { formula, invert } => {
                let mut names = std::array::from_fn(|_| String::new());
                for (name, id) in names.iter_mut().zip(&self.inputs) {
                    *name = slot(*id)?;
                }
                let expr = formula.fold(names, |op, lhs, rhs| {
                    integer::binary(op, ty, lhs, rhs).value
                });
                if invert {
                    integer::bit_not(ty, &expr).value
                } else {
                    expr
                }
            }
        };
        let dst = slot(value.id)?;
        f.out.line(format!("{dst} = {expr};"));
        Ok(true)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn every_replacement_matches_the_requested_four_input_truth_table() {
        let mut window = Window {
            ty: Some(IntTy::U32),
            ..Window::default()
        };
        for (i, bits) in INPUTS.into_iter().take(4).enumerate() {
            let id = LocalId(i as u32);
            window.inputs.push(id);
            window.values.push(Value {
                id,
                bits,
                cost: Cost::LEAF,
            });
        }
        // Each 16-bit pattern is one function of four independent bits.
        // Re-evaluate the proposed expression one row at a time, independently
        // of both the stripe constants and the word-wide evaluator.
        for target in [Target::Portable, Target::Arm64, Target::Metal] {
            let mut hits = 0;
            for table in 0..=u16::MAX {
                let bits = u64::from(table) * 0x0001_0001_0001_0001;
                let Some(expr) = window.cheaper(
                    Value {
                        id: LocalId(4),
                        bits,
                        cost: Cost {
                            ops: 6,
                            depth: 6,
                            registers: 2,
                            shared: false,
                        },
                    },
                    target,
                ) else {
                    continue;
                };
                hits += 1;
                for row in 0..16 {
                    let bit = |id: LocalId| row & (1 << id.0) != 0;
                    let op = |a: bool, op, b: bool| match op {
                        BinOp::BitAnd => a && b,
                        BinOp::BitOr => a || b,
                        BinOp::BitXor => a != b,
                        _ => panic!("unexpected operator"),
                    };
                    let actual = match expr {
                        Replacement::Zero => false,
                        Replacement::Ones => true,
                        Replacement::Copy(id) => bit(id),
                        Replacement::Not(id) => !bit(id),
                        Replacement::ArmSelect { yes, mask, no } => {
                            let input = |i: u8| bit(window.inputs[usize::from(i)]);
                            if input(mask) {
                                input(yes)
                            } else {
                                input(no)
                            }
                        }
                        Replacement::Binary { formula, invert } => {
                            let inputs = std::array::from_fn(|i| bit(LocalId(i as u32)));
                            formula.fold(inputs, |operator, &a, &b| op(a, operator, b)) ^ invert
                        }
                    };
                    assert_eq!(actual, table & (1 << row) != 0, "{expr:?}, row {row}");
                }
            }
            // Constants, literals, read-once trees and seven additional
            // functions for each triple. Count both output polarities.
            assert_eq!(hits, 2 + 8 + 2 * (18 + 84 + 243 + 4 * 7));
        }
    }

    #[test]
    fn reduction_schedule_is_shallower_and_respects_shared_and_pressure_limits() {
        for op in OPS {
            for live in [0b11_1111, 0b10_1101, 0b11_1101] {
                let bits = INPUTS
                    .iter()
                    .enumerate()
                    .filter(|(i, _)| live & (1 << i) != 0)
                    .map(|(_, &x)| x)
                    .reduce(|a, b| apply(op, a, b))
                    .unwrap();
                let chain = Formula::factor(bits, live).unwrap();
                for target in [Target::Arm64, Target::Metal] {
                    let scheduled = chain.balanced(bits, live, target);
                    assert!(scheduled.matches(bits));
                    assert_eq!(
                        scheduled.cost().depth,
                        live.count_ones().ilog2() as u8
                            + u8::from(!live.count_ones().is_power_of_two())
                    );
                    assert_eq!(scheduled.cost().ops, chain.cost().ops);
                    assert_eq!(scheduled.cost().registers, 3);
                    let shared = Cost {
                        shared: true,
                        ..chain.cost()
                    };
                    assert!(!scheduled.cost().improves(shared, target));
                    let pressure = Cost {
                        registers: 4,
                        ..scheduled.cost()
                    };
                    assert!(!pressure.improves(chain.cost(), target));
                }
                assert_eq!(
                    chain.balanced(bits, live, Target::Portable).cost().depth,
                    chain.cost().depth
                );
            }
        }
    }

    #[test]
    fn factors_every_read_once_formula_through_six_inputs() {
        // Enumerate independently, by splitting each set of leaves into
        // two smaller disjoint sets and trying every pair of expressions.
        // This exhaustive search runs only in the test.
        let mut tables = vec![Vec::<u64>::new(); 1 << INPUTS.len()];
        for mask in 1usize..tables.len() {
            if mask.is_power_of_two() {
                tables[mask].push(INPUTS[mask.trailing_zeros() as usize]);
                continue;
            }
            let mut combinations = Vec::new();
            for left in 1..mask {
                let right = mask ^ left;
                if left > right || (left & right) != 0 {
                    continue;
                }
                for &a in &tables[left] {
                    for &b in &tables[right] {
                        combinations.extend([a & b, a | b, a ^ b]);
                    }
                }
            }
            combinations.sort_unstable();
            combinations.dedup();
            let n = mask.count_ones() as usize;
            let expected = [0, 1, 3, 21, 243, 3_933, 81_819][n];
            assert_eq!(combinations.len(), expected, "mask {mask:#x}");
            for &bits in &combinations {
                let plan = Formula::factor(bits, mask as u8)
                    .unwrap_or_else(|| panic!("table {bits:#x}, mask {mask:#x}"));
                assert_eq!(usize::from(plan.len), n - 1);
            }
            tables[mask] = combinations;
        }
    }
}
