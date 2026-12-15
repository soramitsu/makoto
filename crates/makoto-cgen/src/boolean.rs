//! Local truth tables for straight-line integer masks. All bits in a word
//! undergo the same Boolean operation, so six independent inputs fit in a
//! single u64, even when the source type is u128. The table is an exact
//! equivalence test, never a hash or a sample of runtime values.
use super::Function;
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

#[derive(Clone, Copy)]
struct Value {
    id: LocalId,
    bits: u64,
    // Count only operations we can expect to remove if this value is replaced.
    cost: u8,
}

#[derive(Default)]
pub(super) struct Window {
    ty: Option<IntTy>,
    inputs: Vec<LocalId>,
    values: Vec<Value>,
}

// Each step merges two independent subexpressions and puts the result
// in the first slot. At most five binary operations connect six leaves.
#[derive(Debug, Clone, Copy)]
struct Formula {
    steps: [(u8, BinOp, u8); INPUTS.len() - 1],
    len: u8,
}

impl Formula {
    fn fold<T: Default>(
        self,
        mut slots: [T; INPUTS.len()],
        mut op: impl FnMut(BinOp, T, T) -> T,
    ) -> T {
        let mut last = 0;
        for &(a, operator, b) in &self.steps[..usize::from(self.len)] {
            last = usize::from(a);
            let lhs = std::mem::take(&mut slots[last]);
            let rhs = std::mem::take(&mut slots[usize::from(b)]);
            slots[last] = op(operator, lhs, rhs);
        }
        std::mem::take(&mut slots[last])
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
        (formula.fold(INPUTS, apply) == bits).then_some(formula)
    }
}

#[derive(Debug, Clone, Copy)]
enum Replacement {
    Zero,
    Ones,
    Copy(LocalId),
    Not(LocalId),
    Binary(Formula),
}

impl Replacement {
    fn cost(self) -> u8 {
        match self {
            Self::Zero | Self::Ones | Self::Copy(_) => 0,
            Self::Not(_) => 1,
            Self::Binary(formula) => formula.len,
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
        let value = Value { id, bits, cost: 0 };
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
                (!a.bits, a.cost + 1)
            }
            Rvalue::Binary {
                op,
                lhs: Operand::Copy(x),
                rhs: Operand::Copy(y),
            } if OPS.contains(op) => {
                let a = self.read(f, *x)?;
                let b = self.read(f, *y)?;
                (apply(*op, a.bits, b.bits), a.cost + b.cost + 1)
            }
            _ => return None,
        };
        if self.values.iter().any(|v| v.id == *dst) {
            return None;
        }
        Some(Value {
            id: *dst,
            bits,
            cost: cost.min(INPUTS.len() as u8),
        })
    }

    fn cheaper(&self, v: Value) -> Option<Replacement> {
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
        if v.cost < 2 {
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
        // Connecting n independent inputs always costs at least n-1
        // operations. Require a strict improvement over the existing code.
        if live == 0 || live.count_ones() > u32::from(v.cost) {
            return None;
        }
        Formula::factor(v.bits, live).map(Binary)
    }

    pub(super) fn emit(&mut self, f: &mut Function<'_, '_>, stmt: &Stmt) -> GenResult<bool> {
        let Some(mut value) = self.evaluate(f.func, stmt) else {
            self.clear();
            return Ok(false);
        };
        let replacement = self.cheaper(value);
        let uses = f.mask_uses.get_or_insert_with(|| use_counts(f.func));
        if uses[value.id.index()] > 1 {
            value.cost = 0;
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
            Replacement::Binary(formula) => {
                let mut names = std::array::from_fn(|_| String::new());
                for (name, id) in names.iter_mut().zip(&self.inputs) {
                    *name = slot(*id)?;
                }
                formula.fold(names, |op, lhs, rhs| {
                    integer::binary(op, ty, &lhs, &rhs).value
                })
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
        let mut window = Window::default();
        for (i, bits) in INPUTS.into_iter().take(4).enumerate() {
            let id = LocalId(i as u32);
            window.inputs.push(id);
            window.values.push(Value { id, bits, cost: 0 });
        }
        // Each 16-bit pattern is one function of four independent bits.
        // Re-evaluate the proposed expression one row at a time, independently
        // of both the stripe constants and the word-wide evaluator.
        let mut hits = 0;
        for table in 0..=u16::MAX {
            let bits = u64::from(table) * 0x0001_0001_0001_0001;
            let Some(expr) = window.cheaper(Value {
                id: LocalId(4),
                bits,
                cost: 4,
            }) else {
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
                    Replacement::Binary(formula) => {
                        let inputs = std::array::from_fn(|i| bit(LocalId(i as u32)));
                        formula.fold(inputs, |operator, a, b| op(a, operator, b))
                    }
                };
                assert_eq!(actual, table & (1 << row) != 0, "{expr:?}, row {row}");
            }
        }
        // Unique tables by number of live inputs, including both balanced
        // and unbalanced binary trees on four variables.
        assert_eq!(hits, 2 + 8 + 18 + 84 + 243);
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
