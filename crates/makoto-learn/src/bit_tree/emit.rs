//! Compile learned binary tests, without consulting the teacher. Parallel
//! evaluation is a lowering optimization, never a constraint on fitting.
use super::{Bit, Forest, Tree};
use std::fmt::Write;

fn uses(tree: &Tree, bit: Bit) -> bool {
    match tree {
        Tree::Leaf(_) => false,
        Tree::Split { test, low, high } => *test == bit || uses(low, bit) || uses(high, bit),
    }
}

// Hoisting a shared input test makes different tree orders comparable.
fn restrict(tree: &Tree, bit: Bit, value: bool) -> Tree {
    match tree {
        Tree::Leaf(_) => tree.clone(),
        Tree::Split { test, low, high } if *test == bit => {
            restrict(if value { high } else { low }, bit, value)
        }
        Tree::Split { test, low, high } => {
            let low = restrict(low, bit, value);
            let high = restrict(high, bit, value);
            if low == high {
                low
            } else {
                Tree::Split {
                    test: *test,
                    low: Box::new(low),
                    high: Box::new(high),
                }
            }
        }
    }
}

struct Emitter<'a> {
    names: &'a [String],
    widths: &'a [u32],
    width: usize,
}

impl Emitter<'_> {
    // A packed split is valid only if every tree tests its own position in
    // the same source word. A mask then implements all the ifs in parallel.
    fn packed(&self, trees: &[&Tree]) -> Option<String> {
        let width = self.width;
        let zero = format!("0u{width}");
        let ones = format!("u{width}::MAX");
        if trees.iter().all(|t| matches!(t, Tree::Leaf(false))) {
            return Some(zero);
        }
        if trees.iter().all(|t| matches!(t, Tree::Leaf(true))) {
            return Some(ones);
        }
        let Tree::Split { test: first, .. } = trees[0] else {
            return None;
        };
        if self.widths[first.column] as usize != width {
            return None;
        }
        let (mut lows, mut highs) = (Vec::new(), Vec::new());
        for (i, tree) in trees.iter().enumerate() {
            let Tree::Split { test, low, high } = tree else {
                return None;
            };
            if test.column != first.column || test.bit as usize != i {
                return None;
            }
            lows.push(low.as_ref());
            highs.push(high.as_ref());
        }
        let mask = &self.names[first.column];
        let low = self.packed(&lows)?;
        let high = self.packed(&highs)?;
        // Simplify the standard mask select when one or both arms are constant.
        Some(if low == high {
            low
        } else if low == zero && high == ones {
            mask.clone()
        } else if low == ones && high == zero {
            format!("(!{mask})")
        } else if low == zero {
            format!("({mask} & {high})")
        } else if high == zero {
            format!("((!{mask}) & {low})")
        } else {
            format!("(({mask} & {high}) | ((!{mask}) & {low}))")
        })
    }

    fn write_bit(&self, tree: &Tree, index: usize, out: &mut String) {
        let width = self.width;
        match tree {
            Tree::Leaf(v) => write!(out, "{}u{width}", u64::from(*v) << index).unwrap(),
            Tree::Split { test, low, high } => {
                let name = &self.names[test.column];
                out.push_str("(if ");
                if self.widths[test.column] == 1 {
                    out.push_str(name);
                } else {
                    write!(out, "({name} & {}) != 0", 1u64 << test.bit).unwrap();
                }
                out.push_str(" { ");
                self.write_bit(high, index, out);
                out.push_str(" } else { ");
                self.write_bit(low, index, out);
                out.push_str(" })");
            }
        }
    }
}

impl Forest {
    /// Lower a fitted unsigned result to Makoto. Column widths are in bits,
    /// with one reserved for bool. Names must be valid typed access paths.
    pub fn expression(&self, names: &[String], widths: &[u32]) -> Result<String, String> {
        let width = self.trees.len();
        let active = self.active();
        if names.len() != widths.len()
            || !matches!(width, 8 | 16 | 32 | 64)
            || widths.iter().any(|w| !matches!(w, 1 | 8 | 16 | 32 | 64))
            || active
                .iter()
                .any(|b| b.column >= widths.len() || b.bit >= widths[b.column])
        {
            return Err("invalid bit-tree emission layout".into());
        }
        let emit = Emitter {
            names,
            widths,
            width,
        };
        // Try moving a shared Boolean test to the top before vectorizing.
        // If the subtrees do not align, preserve the original decisions.
        if let Some(&guard) = active
            .iter()
            .find(|&&b| widths[b.column] == 1 && self.trees.iter().all(|t| uses(t, b)))
        {
            let branch = |value| {
                let trees: Vec<_> = self
                    .trees
                    .iter()
                    .map(|t| restrict(t, guard, value))
                    .collect();
                emit.packed(&trees.iter().collect::<Vec<_>>())
            };
            if let (Some(yes), Some(no)) = (branch(true), branch(false)) {
                return Ok(format!(
                    "if {} {{ {yes} }} else {{ {no} }}",
                    names[guard.column]
                ));
            }
        }
        if let Some(word) = emit.packed(&self.trees.iter().collect::<Vec<_>>()) {
            return Ok(word);
        }
        let mut expression = String::new();
        for (i, tree) in self.trees.iter().enumerate() {
            if !matches!(tree, Tree::Leaf(false)) {
                if !expression.is_empty() {
                    expression.push_str(" | ");
                }
                emit.write_bit(tree, i, &mut expression);
            }
        }
        Ok(expression)
    }
}

#[cfg(test)]
mod tests {
    use super::super::fit;
    use super::{Bit, Forest, Tree};

    #[test]
    fn fallback_preserves_nested_word_and_boolean_tests_and_skips_zero_terms() {
        let mut trees = vec![Tree::Leaf(false); 8];
        trees[2] = Tree::Split {
            test: Bit { column: 0, bit: 0 },
            high: Box::new(Tree::Split {
                test: Bit { column: 1, bit: 7 },
                high: Box::new(Tree::Leaf(false)),
                low: Box::new(Tree::Leaf(true)),
            }),
            low: Box::new(Tree::Leaf(false)),
        };
        trees[6] = Tree::Leaf(true);
        let names = ["flag".to_owned(), "v".to_owned()];
        assert_eq!(
            Forest { trees }.expression(&names, &[1, 8]).unwrap(),
            "(if flag { (if (v & 128) != 0 { 0u8 } else { 4u8 }) } else { 0u8 }) | 64u8"
        );
    }

    #[test]
    fn packed_identity_and_nonlocal_fallback() {
        let x: Vec<_> = (0..256).map(|a| vec![a]).collect();
        let y: Vec<_> = (0..256).collect();
        let names = ["v".to_string()];
        let forest = fit(&x, &[8], &y, 8).unwrap();
        assert_eq!(forest.expression(&names, &[8]).unwrap(), "v");
        assert!(forest.expression(&names, &[]).is_err());
        let swapped: Vec<_> = y.iter().map(|&v| (v >> 7) | ((v & 1) << 7)).collect();
        let model = fit(&x, &[8], &swapped, 8).unwrap();
        let expr = model.expression(&names, &[8]).unwrap();
        assert!(expr.contains("(v & 128) != 0 { 1u8 }"));
        assert!(expr.contains("(v & 1) != 0 { 128u8 }"));
    }
}
