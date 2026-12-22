//! Lower the fitted integer expression. Parallel word evaluation is legal
//! only if all places have the same normalized polynomial and each place
//! produces zero or one (so addition never carries between places).
use super::{maximum, Model};
use std::collections::BTreeMap;

const MAX_SOURCE: usize = 1 << 18;
const MAX_WORK: usize = 1 << 20;

type Polynomial = BTreeMap<Vec<usize>, i128>;

fn add(p: &mut Polynomial, vars: Vec<usize>, coefficient: i128) -> Option<()> {
    let sum = p
        .get(&vars)
        .copied()
        .unwrap_or(0)
        .checked_add(coefficient)?;
    if sum == 0 {
        p.remove(&vars);
    } else {
        p.insert(vars, sum);
    }
    Some(())
}

// Each mask variable stands for the digit at the current place. A scalar
// Boolean has the same value at every place. Keep only nonzero terms.
fn common_place(m: &Model, widths: &[u32]) -> Option<Polynomial> {
    let width = m.output_width;
    for axis in &m.axes {
        let w = widths[axis.column];
        if w != 1 && (w != width || !axis.scales.iter().copied().eq((0..w).map(|i| 1u64 << i))) {
            return None;
        }
    }
    let unit = i128::from(maximum(width));
    if m.intercept % unit != 0 {
        return None;
    }
    let mut common = Polynomial::new();
    add(&mut common, vec![], m.intercept / unit)?;
    let mut places = vec![Polynomial::new(); width as usize];
    for term in &m.terms {
        let mut vars = Vec::new();
        let mut place = None;
        for &(a, i) in &term.factors {
            let col = m.axes[a].column;
            if widths[col] != 1 && *place.get_or_insert(i) != i {
                return None;
            }
            vars.push(col);
        }
        vars.sort_unstable();
        vars.dedup(); // The digits here are 0 or 1.
        let (target, weight) = match place {
            Some(i) => (&mut places[i], 1i128 << i),
            None => (&mut common, unit),
        };
        if term.coefficient % weight != 0 {
            return None;
        }
        add(target, vars, term.coefficient / weight)?;
    }
    let first = places.pop()?;
    if first.is_empty() || !places.iter().all(|p| *p == first) {
        return None;
    }
    for (vars, c) in first {
        add(&mut common, vars, c)?;
    }
    Some(common)
}

// Cofactor the sparse polynomial by setting a variable to 0 and 1.
// The work budget bounds expansion, with no dependency or recursion limit.
fn packed(m: &Model, names: &[String], widths: &[u32]) -> Option<String> {
    enum Step {
        Visit(Polynomial),
        Combine(usize),
    }
    let zero = format!("0u{}", m.output_width);
    let ones = format!("u{}::MAX", m.output_width);
    let mut work = MAX_WORK;
    let mut todo = vec![Step::Visit(common_place(m, widths)?)];
    let mut values: Vec<String> = Vec::new();
    while let Some(step) = todo.pop() {
        let text = match step {
            Step::Visit(p) => {
                if let Some(&col) = p.keys().flatten().min_by_key(|&&c| (widths[c], c)) {
                    let (mut lo, mut hi) = (Polynomial::new(), Polynomial::new());
                    for (mut vars, coeff) in p {
                        work = work.checked_sub(1 + vars.len())?;
                        if let Ok(j) = vars.binary_search(&col) {
                            vars.remove(j);
                        } else {
                            lo.insert(vars.clone(), coeff);
                        }
                        add(&mut hi, vars, coeff)?;
                    }
                    todo.push(Step::Combine(col));
                    todo.push(Step::Visit(hi));
                    todo.push(Step::Visit(lo));
                    continue;
                }
                match p.values().next().copied() {
                    None => zero.clone(),
                    Some(1) => ones.clone(),
                    _ => return None,
                }
            }
            Step::Combine(col) => {
                let hi = values.pop()?;
                let lo = values.pop()?;
                let x = &names[col];
                if hi == lo {
                    lo
                } else if widths[col] == 1 {
                    format!("if {x} {{ {hi} }} else {{ {lo} }}")
                } else if lo == zero && hi == ones {
                    x.clone()
                } else if lo == ones && hi == zero {
                    format!("(!{x})")
                } else if lo == zero {
                    format!("({x} & {hi})")
                } else if hi == zero {
                    format!("({lo} & (!{x}))")
                } else {
                    format!("(({x} & {hi}) | ((!{x}) & {lo}))")
                }
            }
        };
        work = work.checked_sub(text.len())?;
        values.push(text);
    }
    values.pop().filter(|text| text.len() <= MAX_SOURCE)
}

// Bound each product and every partial sum over the declared input domain.
// A negative coefficient becomes a subtraction. Reject the expression if
// the independent intervals do not establish safety for the result type.
fn arithmetic(m: &Model, names: &[String], widths: &[u32]) -> Option<String> {
    let out = m.output_width;
    let limit = i128::from(maximum(out));
    let (mut low, mut high) = (m.intercept, m.intercept);
    if !(0..=limit).contains(&m.intercept) {
        return None;
    }
    let mut text = String::new();
    if m.intercept != 0 {
        text = format!("{}u{out}", m.intercept);
    }
    let mut terms: Vec<_> = m.terms.iter().filter(|t| t.coefficient != 0).collect();
    terms.sort_by_cached_key(|t| {
        t.factors
            .iter()
            .map(|&(a, i)| (m.axes[a].column, i))
            .collect::<Vec<_>>()
    });
    for t in terms {
        let mut bound = t.coefficient.checked_abs()?;
        let mut parts = Vec::new();
        if bound != 1 || t.factors.is_empty() {
            parts.push(format!("{bound}u{out}"));
        }
        for &(a, i) in &t.factors {
            let axis = &m.axes[a];
            let w = widths[axis.column];
            let name = &names[axis.column];
            let scale = axis.scales[i];
            let radix = axis.scales.get(i + 1).map(|next| next / scale);
            let upper = radix.map_or(maximum(w) / scale, |r| r - 1);
            bound = bound.checked_mul(i128::from(upper))?;
            let mut x = name.clone();
            if scale > 1 {
                x = format!("{x} / {scale}");
            }
            if let Some(r) = radix {
                x = format!("{x} % {r}");
            }
            if (scale > 1 || radix.is_some())
                && (w != out || !parts.is_empty() || t.factors.len() > 1)
            {
                x = format!("({x})");
            }
            parts.push(if w == 1 {
                format!("(if {name} {{ 1u{out} }} else {{ 0u{out} }})")
            } else if w != out {
                format!("({x} as u{out})")
            } else {
                x
            });
        }
        if t.coefficient < 0 {
            low = low.checked_sub(bound)?;
            text.push_str(" - ");
        } else {
            high = high.checked_add(bound)?;
            if !text.is_empty() {
                text.push_str(" + ");
            }
        }
        if low < 0 || high > limit {
            return None;
        }
        text.push_str(&parts.join(" * "));
        if text.len() > MAX_SOURCE {
            return None;
        }
    }
    Some(if text.is_empty() {
        format!("0u{out}")
    } else {
        text
    })
}

impl Model {
    /// Render typed field paths supplied after fitting. A width of one
    /// denotes a Boolean input. Scale indices address least places first.
    pub fn expression(&self, names: &[String], widths: &[u32]) -> Result<String, String> {
        if !matches!(self.output_width, 8 | 16 | 32 | 64)
            || names.len() != widths.len()
            || widths.iter().any(|w| !matches!(w, 1 | 8 | 16 | 32 | 64))
            || self.axes.iter().any(|a| {
                a.column >= widths.len()
                    || a.scales.first() != Some(&1)
                    || a.scales
                        .windows(2)
                        .any(|p| p[1] <= p[0] || p[1] % p[0] != 0)
                    || a.scales
                        .last()
                        .is_none_or(|&p| p > maximum(widths[a.column]))
            })
            || self
                .terms
                .iter()
                .flat_map(|t| &t.factors)
                .any(|&(a, i)| self.axes.get(a).is_none_or(|x| i >= x.scales.len()))
        {
            return Err("invalid numeric representation layout".into());
        }
        packed(self, names, widths)
            .or_else(|| arithmetic(self, names, widths))
            .ok_or_else(|| {
                "cannot safely emit the fitted arithmetic within the source budget".into()
            })
    }
}
