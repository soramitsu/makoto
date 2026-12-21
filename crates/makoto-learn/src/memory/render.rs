//! Lower the frozen memory directly, with optional certified word packing.
use super::{limit, pack, Block, Model};

impl Model {
    pub fn expression(&self, names: &[String]) -> Result<String, String> {
        if !matches!(self.output, 8 | 16 | 32 | 64)
            || self
                .axes
                .iter()
                .any(|a| a.column >= names.len() || !matches!(a.width, 1 | 8 | 16 | 32 | 64))
        {
            return Err("invalid response memory layout".into());
        }
        if let Some(expr) = pack::expression(self, names) {
            return Ok(expr);
        }
        let mut bounds: Vec<_> = self.axes.iter().map(|a| (0, limit(a.width))).collect();
        self.region(names, &mut bounds, self.root, self.base, &mut (1 << 18), 0)
            .ok_or_else(|| "cannot render response memory within the source budget".into())
    }

    fn region(
        &self,
        names: &[String],
        bounds: &mut [(u64, u64)],
        node: usize,
        base: i128,
        left: &mut usize,
        depth: usize,
    ) -> Option<String> {
        if depth > 256 {
            return None;
        }
        let width = self.output;
        let literal = |x: i128| {
            (0..=i128::from(limit(width)))
                .contains(&x)
                .then(|| format!("{x}u{width}"))
        };
        let text = match self.blocks.get(node)? {
            Block::Flat => literal(base)?,
            Block::Table(data) => {
                let mut length = 1usize;
                let mut address = None;
                for (i, &(lo, hi)) in bounds.iter().enumerate() {
                    if lo == hi {
                        continue;
                    }
                    let n = usize::try_from(hi - lo).ok()?.checked_add(1)?;
                    length = length.checked_mul(n)?;
                    let a = &self.axes[i];
                    let path = &names[a.column];
                    let local = if a.width == 1 {
                        format!("if {path} {{ 1usize }} else {{ 0usize }}")
                    } else if lo == 0 {
                        format!("{path} as usize")
                    } else {
                        format!("({path} - {lo}) as usize")
                    };
                    address = Some(match address {
                        None => local,
                        Some(prev) => format!("({prev}) * {n} + ({local})"),
                    });
                }
                if length != data.len() {
                    return None;
                }
                let items = data
                    .iter()
                    .map(|&v| literal(base.checked_add(v)?))
                    .collect::<Option<Vec<_>>>()?;
                format!(
                    "[{}][{}]",
                    items.join(", "),
                    address.unwrap_or_else(|| "0".into())
                )
            }
            &Block::Split {
                axis,
                cut,
                low,
                high,
                delta,
            } => {
                let (lo, hi) = *bounds.get(axis)?;
                if cut == 0 || cut > hi - lo || low >= node || high >= node {
                    return None;
                }
                let pivot = lo + cut;
                bounds[axis] = (lo, pivot - 1);
                let l = self.region(names, bounds, low, base, left, depth + 1)?;
                bounds[axis] = (pivot, hi);
                let h = self.region(
                    names,
                    bounds,
                    high,
                    base.checked_add(delta)?,
                    left,
                    depth + 1,
                )?;
                bounds[axis] = (lo, hi);
                let a = &self.axes[axis];
                let x = &names[a.column];
                if a.width == 1 {
                    format!("if {x} {{ {h} }} else {{ {l} }}")
                } else {
                    format!("if {x} < {pivot} {{ {l} }} else {{ {h} }}")
                }
            }
        };
        *left = left.checked_sub(text.len())?;
        Some(text)
    }
}
