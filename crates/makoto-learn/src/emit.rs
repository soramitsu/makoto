//! Lower integer models to expressions with checked i64 intermediates.
//! Reject unsafe partial sums even when the final value would be in range.
use crate::{Bounds, Linear, Model, Tree};
use std::fmt::Write;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Expression {
    pub statements: String,
    pub value: String,
    /// Static arithmetic and branch estimate, independent of host timing.
    pub cost: usize,
}

impl Bounds {
    fn point(n: i64) -> Self {
        Self { min: n, max: n }
    }
    fn add_product(&mut self, input: Self, weight: i64) -> Option<()> {
        let a = input.min.checked_mul(weight)?;
        let b = input.max.checked_mul(weight)?;
        self.min = self.min.checked_add(a.min(b))?;
        self.max = self.max.checked_add(a.max(b))?;
        Some(())
    }
}

struct Sum {
    text: String,
    range: Bounds,
    cost: usize,
}

impl Linear {
    fn plus_scaled(&self, other: &Self, weight: i64) -> Option<Self> {
        if self.weights.len() != other.weights.len() {
            return None;
        }
        let combine = |a: i64, b: i64| a.checked_add(weight.checked_mul(b)?);
        Some(Self {
            bias: combine(self.bias, other.bias)?,
            weights: self
                .weights
                .iter()
                .zip(&other.weights)
                .map(|(&a, &b)| combine(a, b))
                .collect::<Option<_>>()?,
        })
    }
}

impl Sum {
    fn product(&mut self, value: &str, bounds: Bounds, weight: i64) -> Option<()> {
        if weight == 0 {
            return Some(());
        }
        self.range.add_product(bounds, weight)?;
        if weight == -1 && !self.text.is_empty() {
            write!(&mut self.text, " - {value}").unwrap();
            self.cost += 1;
            return Some(());
        }
        if !self.text.is_empty() {
            self.text.push_str(" + ");
            self.cost += 1;
        }
        self.text.push_str(value);
        if weight != 1 {
            write!(&mut self.text, " * ({weight}i64)").unwrap();
            self.cost += 1;
        }
        Some(())
    }
    fn linear(linear: &Linear, features: &[String], inputs: &[Bounds]) -> Option<Self> {
        if linear.weights.len() != inputs.len() {
            return None;
        }
        let mut sum = Self {
            text: if linear.bias == 0 {
                String::new()
            } else {
                format!("{}i64", linear.bias)
            },
            range: Bounds::point(linear.bias),
            cost: 0,
        };
        // Emit differences directly. Check the partial sums in emitted order.
        for negative in [false, true] {
            for ((feature, &bounds), &weight) in features.iter().zip(inputs).zip(&linear.weights) {
                if (weight < 0) == negative {
                    sum.product(feature, bounds, weight)?;
                }
            }
        }
        if sum.text.is_empty() {
            sum.text.push_str("0i64");
        }
        Some(sum)
    }
    // Fold a single rectifier into two affine branches. The active
    // branch is L + wH. Testing H >= 0 avoids evaluating both branches,
    // and the resulting envelope often removes both saturating clamps.
    fn piecewise(
        linear: &Linear,
        unit: &Linear,
        weight: i64,
        features: &[String],
        inputs: &[Bounds],
    ) -> Option<Self> {
        let active = linear.plus_scaled(unit, weight)?;
        let a = Self::linear(&active, features, inputs)?;
        let b = Self::linear(linear, features, inputs)?;
        // Compare the positive and negative parts directly so a simple
        // comparison of two coordinates stays a comparison after lowering.
        let part = |sign: i64| {
            let half = Linear {
                bias: unit.bias.checked_mul(sign)?.max(0),
                weights: unit
                    .weights
                    .iter()
                    .map(|v| Some(v.checked_mul(sign)?.max(0)))
                    .collect::<Option<_>>()?,
            };
            Self::linear(&half, features, inputs)
        };
        let (left, right) = (part(1)?, part(-1)?);
        let opposite = linear.bias.checked_neg() == Some(active.bias)
            && linear
                .weights
                .iter()
                .zip(&active.weights)
                .all(|(&x, &y)| x.checked_neg() == Some(y));
        // For w >= 0 the result is max(a,b); for w < 0 it is min(a,b).
        let mut range = if weight >= 0 {
            Bounds {
                min: a.range.min.max(b.range.min),
                max: a.range.max.max(b.range.max),
            }
        } else {
            Bounds {
                min: a.range.min.min(b.range.min),
                max: a.range.max.min(b.range.max),
            }
        };
        if opposite {
            if weight >= 0 {
                range.min = range.min.max(0);
            } else {
                range.max = range.max.min(0);
            }
        }
        Some(Self {
            text: format!(
                "(if {} >= {} {{ {} }} else {{ {} }})",
                left.text, right.text, a.text, b.text
            ),
            cost: 3 + left.cost + right.cost + a.cost.max(b.cost),
            range,
        })
    }

    fn deep(
        layers: &[Vec<Linear>],
        readout: &Linear,
        features: &[String],
        inputs: &[Bounds],
        prefix: &str,
        statements: &mut String,
    ) -> Option<Self> {
        if layers.len() < 2 {
            return None;
        }
        let mut names = features.to_vec();
        let mut ranges = inputs.to_vec();
        let mut cost = 0;
        for layer in layers {
            if layer.is_empty() {
                return None;
            }
            // Units within a layer cannot observe one another.
            let start = names.len();
            for unit in layer {
                let sum = Self::linear(unit, &names[..start], &ranges[..start])?;
                let i = names.len() - features.len();
                let z = format!("{prefix}z{i}");
                let h = format!("{prefix}h{i}");
                let value = if sum.range.max <= 0 {
                    String::from("0i64")
                } else if sum.range.min >= 0 {
                    cost += sum.cost;
                    sum.text
                } else {
                    writeln!(statements, "let {z} = {};", sum.text).unwrap();
                    cost += sum.cost + 2;
                    format!("if {z} > 0 {{ {z} }} else {{ 0i64 }}")
                };
                writeln!(statements, "let {h} = {value};").unwrap();
                names.push(h);
                ranges.push(Bounds {
                    min: sum.range.min.max(0),
                    max: sum.range.max.max(0),
                });
            }
        }
        let mut out = Self::linear(readout, &names, &ranges)?;
        out.cost += cost;
        if let Some((code, folded)) = Self::fold_chain(layers, readout, features, inputs, prefix) {
            if folded.cost <= out.cost {
                *statements = code;
                return Some(folded);
            }
        }
        Some(out)
    }

    // L + w * ReLU(H) = max(L, L+wH) for positive w, min for negative
    // w. If the inactive branch uses only original inputs at every step,
    // repeated substitution yields a linear-size chain of comparisons.
    // Its tighter range can eliminate unnecessary saturation branches.
    fn fold_chain(
        layers: &[Vec<Linear>],
        readout: &Linear,
        features: &[String],
        inputs: &[Bounds],
        prefix: &str,
    ) -> Option<(String, Self)> {
        let mut next = readout.clone();
        let mut branches = Vec::new();
        for layer in layers.iter().rev() {
            let [unit] = layer.as_slice() else {
                return None;
            };
            let w = next.weights.pop()?;
            if w == 0 || next.weights[inputs.len()..].iter().any(|&x| x != 0) {
                return None;
            }
            let mut base = next.clone();
            base.weights.truncate(inputs.len());
            branches.push((Self::linear(&base, features, inputs)?, w > 0));
            next = next.plus_scaled(unit, w)?;
        }
        let mut result = Self::linear(&next, features, inputs)?;
        let mut code = String::new();
        for (i, (other, maximum)) in branches.into_iter().rev().enumerate() {
            let (op, limit): (&str, fn(i64, i64) -> i64) = if maximum {
                (">=", i64::max)
            } else {
                ("<=", i64::min)
            };
            let name = format!("{prefix}h{i}");
            writeln!(
                code,
                "let {name} = if {a} {op} {b} {{ {a} }} else {{ {b} }};",
                a = result.text,
                b = other.text
            )
            .unwrap();
            result.range.min = limit(result.range.min, other.range.min);
            result.range.max = limit(result.range.max, other.range.max);
            result.cost += other.cost + 3;
            result.text = name;
        }
        Some((code, result))
    }

    fn boosted(bias: i64, trees: &[Tree], features: &[String]) -> Option<Self> {
        let mut sum = Self {
            text: if bias == 0 && !trees.is_empty() {
                String::new()
            } else {
                format!("{bias}i64")
            },
            range: Bounds::point(bias),
            cost: 0,
        };
        // Check each partial sum in prediction order. Reuse the ordinary
        // final clamp after all signed corrections have been added.
        for tree in trees {
            if !sum.text.is_empty() {
                sum.text.push_str(" + ");
                sum.cost += 1;
            }
            sum.text.push('(');
            let (range, cost) = Self::write_tree(tree, features, &mut sum.text)?;
            sum.text.push(')');
            sum.range.add_product(range, 1)?;
            sum.cost += cost;
        }
        Some(sum)
    }

    fn tree(tree: &Tree, features: &[String]) -> Option<Self> {
        let mut text = String::new();
        let (range, cost) = Self::write_tree(tree, features, &mut text)?;
        Some(Self { text, range, cost })
    }

    // Write every branch directly to the result. Only the bounds and longest
    // execution path need to travel back up from a subtree.
    fn write_tree(tree: &Tree, features: &[String], text: &mut String) -> Option<(Bounds, usize)> {
        match tree {
            Tree::Leaf(n) => {
                write!(text, "{n}i64").ok()?;
                Some((Bounds::point(*n), 0))
            }
            Tree::Split {
                feature,
                threshold,
                left,
                right,
            } => {
                write!(text, "if {} <= {threshold}i64 {{ ", features.get(*feature)?).ok()?;
                let (a, left_cost) = Self::write_tree(left, features, text)?;
                text.push_str(" } else { ");
                let (b, right_cost) = Self::write_tree(right, features, text)?;
                text.push_str(" }");
                Some((
                    Bounds {
                        min: a.min.min(b.min),
                        max: a.max.max(b.max),
                    },
                    3 + left_cost.max(right_cost),
                ))
            }
        }
    }
}
impl Model {
    /// Use caller-supplied i64 expressions and a fresh identifier prefix.
    /// On success, all intermediates fit for the full declared input box.
    pub fn emit(
        &self,
        features: &[String],
        inputs: &[Bounds],
        output: Bounds,
        prefix: &str,
    ) -> Option<Expression> {
        if inputs.len() != features.len()
            || inputs.iter().any(|b| b.min > b.max)
            || output.min > output.max
        {
            return None;
        }
        let mut statements = String::new();
        let mut sum = match self {
            Self::Constant(c) => Sum {
                text: format!("{c}i64"),
                range: Bounds::point(*c),
                cost: 0,
            },
            Self::Tree(t) => Sum::tree(t, features)?,
            Self::Boosted { bias, trees } => Sum::boosted(*bias, trees, features)?,
            Self::Deep {
                readout: linear,
                divisor,
                ..
            }
            | Self::Affine { linear, divisor }
            | Self::Relu {
                linear, divisor, ..
            } => {
                if *divisor <= 0 {
                    return None;
                }
                let mut sum = if let Self::Deep { layers, .. } = self {
                    Sum::deep(layers, linear, features, inputs, prefix, &mut statements)?
                } else {
                    Sum::linear(linear, features, inputs)?
                };
                if let Self::Relu { hidden, .. } = self {
                    for (i, (unit, weight)) in hidden.iter().enumerate() {
                        let h = Sum::linear(unit, features, inputs)?;
                        let name = format!("{prefix}h{i}");
                        writeln!(statements, "let {name} = {};", h.text).unwrap();
                        let ramp = format!("(if {name} > 0 {{ {name} }} else {{ 0i64 }})");
                        sum.cost += h.cost + 2;
                        sum.product(
                            &ramp,
                            Bounds {
                                min: h.range.min.max(0),
                                max: h.range.max.max(0),
                            },
                            *weight,
                        )?;
                    }
                    // Keep the original lowering if a combined coefficient
                    // or a regrouped intermediate may exceed i64.
                    if let [(unit, weight)] = hidden.as_slice() {
                        if let Some(folded) =
                            Sum::piecewise(linear, unit, *weight, features, inputs)
                        {
                            statements.clear();
                            sum = folded;
                        }
                    }
                }
                if *divisor > 1 {
                    // Express truncation in terms of division on magnitudes.
                    // The native linear prover knows the unsigned quotient
                    // inequalities. A signed intermediate can cross zero.
                    let quotient = |s: &str| format!("((({s}) as u64) / {divisor}u64) as i64");
                    sum.text = if sum.range.min >= 0 {
                        quotient(&sum.text)
                    } else if sum.range.min == i64::MIN {
                        // MIN has no positive i64 magnitude.
                        format!("({}) / {divisor}i64", sum.text)
                    } else {
                        let n = format!("{prefix}num");
                        writeln!(statements, "let {n} = {};", sum.text).unwrap();
                        let negative = format!("0i64 - ({})", quotient(&format!("0i64 - {n}")));
                        sum.cost += 2;
                        if sum.range.max <= 0 {
                            negative
                        } else {
                            sum.cost += 2;
                            format!("(if {n} < 0 {{ {negative} }} else {{ {} }})", quotient(&n))
                        }
                    };
                    sum.cost += if divisor.count_ones() == 1 { 1 } else { 4 };
                    sum.range.min /= divisor;
                    sum.range.max /= divisor;
                }
                sum
            }
        };
        let mut clamp = String::new();
        let raw = format!("{prefix}raw");
        for (needed, op, limit) in [
            (sum.range.min < output.min, "<", output.min),
            (sum.range.max > output.max, ">", output.max),
        ] {
            if needed {
                write!(clamp, "if {raw} {op} {limit}i64 {{ {limit}i64 }} else ").unwrap();
                sum.cost += 2;
            }
        }
        if !clamp.is_empty() {
            writeln!(statements, "let {raw} = {};", sum.text).unwrap();
            sum.text = format!("({clamp}{{ {raw} }})");
        }
        Some(Expression {
            statements,
            value: sum.text,
            cost: sum.cost,
        })
    }
}
