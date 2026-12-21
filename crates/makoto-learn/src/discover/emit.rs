//! Lower learned tables by Shannon expansion. Parallelism is established
//! from the fitted wiring only, with scalar lowering for arbitrary layouts.
use super::{Graph, Wire};

// Bound intermediate text too, since expansion can duplicate shared nodes.
const MAX_WORK: usize = 1 << 20;
const MAX_SOURCE: usize = 1 << 18;

fn bounded(text: String, left: &mut usize) -> Option<String> {
    *left = left.checked_sub(text.len())?;
    Some(text)
}

// The last pin is the most significant table index bit.
fn expand(
    table: &[bool],
    pins: &[String],
    zero: &str,
    ones: &str,
    left: &mut usize,
) -> Option<String> {
    let Some((mask, rest)) = pins.split_last() else {
        return Some(if table[0] { ones } else { zero }.to_owned());
    };
    let (lo, hi) = table.split_at(table.len() / 2);
    if mask == zero || mask == ones {
        return expand(if mask == zero { lo } else { hi }, rest, zero, ones, left);
    }
    let low = expand(lo, rest, zero, ones, left)?;
    let high = expand(hi, rest, zero, ones, left)?;
    if low == high {
        return Some(low);
    }
    let text = if low == zero && high == ones {
        mask.clone()
    } else if low == ones && high == zero {
        format!("(!{mask})")
    } else if zero == "false" {
        format!("(if {mask} {{ {high} }} else {{ {low} }})")
    } else if low == zero {
        format!("({mask} & {high})")
    } else if high == zero {
        format!("({low} & (!{mask}))")
    } else if table == [false, true, true, false] {
        // Aligned XOR lanes. Preserve the word operation for contracts
        // that use it directly instead of expanding to two masked terms.
        format!("({low} ^ {mask})")
    } else {
        format!("(({mask} & {high}) | ((!{mask}) & {low}))")
    };
    bounded(text, left)
}

struct Render<'a> {
    graph: &'a Graph,
    names: &'a [String],
    widths: &'a [u32],
    zero: String,
    ones: String,
}

impl Render<'_> {
    // Render a single Boolean or a whole word whose lanes use identical
    // tables at each level. A scalar Boolean broadcast can be hoisted.
    fn lanes(
        &self,
        wires: &[Wire],
        guard: &mut Option<usize>,
        value: bool,
        depth: usize,
        left: &mut usize,
    ) -> Option<String> {
        *left = left.checked_sub(1)?;
        if depth > 64 {
            return None;
        }
        let scalar = wires.len() == 1;
        let (zero, ones) = if scalar {
            ("false", "true")
        } else {
            (self.zero.as_str(), self.ones.as_str())
        };
        let text = match wires[0] {
            Wire::Value(v) => {
                if !wires.iter().all(|&w| w == wires[0]) {
                    return None;
                }
                (if v { ones } else { zero }).to_owned()
            }
            Wire::Input(bit) => {
                let name = &self.names[bit.column];
                let width = self.widths[bit.column];
                let aligned = width as usize == wires.len()
                    && wires.iter().enumerate().all(|(i,w)| {
                        matches!(w, Wire::Input(b) if b.column == bit.column && b.bit as usize == i)
                    });
                if aligned {
                    name.clone()
                } else if scalar {
                    format!("(({name} & {}) != 0)", 1u64 << bit.bit)
                } else if width == 1 && wires.iter().all(|&w| w == wires[0]) {
                    if *guard.get_or_insert(bit.column) != bit.column {
                        return None;
                    }
                    (if value { ones } else { zero }).to_owned()
                } else {
                    return None;
                }
            }
            Wire::Node(i) => {
                let node = &self.graph.nodes[i];
                let group: Vec<_> = wires
                    .iter()
                    .map(|w| match *w {
                        Wire::Node(k) if self.graph.nodes[k].table == node.table => {
                            Some(&self.graph.nodes[k])
                        }
                        _ => None,
                    })
                    .collect::<Option<_>>()?;
                let mut pins = Vec::new();
                for j in 0..node.pins.len() {
                    let inputs: Vec<_> = group.iter().map(|n| n.pins[j]).collect();
                    pins.push(self.lanes(&inputs, guard, value, depth + 1, left)?);
                }
                return expand(&self.graph.tables[node.table], &pins, zero, ones, left);
            }
        };
        bounded(text, left)
    }

    fn packed(&self, left: &mut usize) -> Option<String> {
        let mut guard = None;
        let yes = self.lanes(&self.graph.outputs, &mut guard, true, 0, left)?;
        if let Some(column) = guard {
            let no = self.lanes(&self.graph.outputs, &mut guard, false, 0, left)?;
            if yes != no {
                return Some(format!(
                    "if {} {{ {yes} }} else {{ {no} }}",
                    self.names[column]
                ));
            }
        }
        Some(yes)
    }

    fn scalar(&self, left: &mut usize) -> Option<String> {
        let width = self.graph.outputs.len();
        let mut terms = Vec::new();
        for (i, wire) in self.graph.outputs.iter().enumerate() {
            let check = self.lanes(std::slice::from_ref(wire), &mut None, false, 0, left)?;
            let on = format!("{}u{width}", 1u64 << i);
            match check.as_str() {
                "false" => (),
                "true" => terms.push(on),
                _ => terms.push(format!("(if {check} {{ {on} }} else {{ {} }})", self.zero)),
            }
        }
        Some(if terms.is_empty() {
            self.zero.clone()
        } else {
            terms.join(" | ")
        })
    }
}

impl Graph {
    /// Emit a Makoto unsigned expression given typed column access paths.
    pub fn expression(&self, names: &[String], widths: &[u32]) -> Result<String, String> {
        let width = self.outputs.len();
        let valid = |wire: &Wire, prior: usize| match *wire {
            Wire::Input(b) => widths.get(b.column).is_some_and(|&w| b.bit < w),
            Wire::Value(_) => true,
            Wire::Node(i) => i < prior,
        };
        if !matches!(width, 8 | 16 | 32 | 64)
            || names.len() != widths.len()
            || widths.iter().any(|w| !matches!(w, 1 | 8 | 16 | 32 | 64))
            || self.outputs.iter().any(|w| !valid(w, self.nodes.len()))
            || self.nodes.iter().enumerate().any(|(i, n)| {
                n.pins.len() > 10
                    || n.pins.iter().any(|w| !valid(w, i))
                    || self
                        .tables
                        .get(n.table)
                        .is_none_or(|t| t.len() != 1 << n.pins.len())
            })
        {
            return Err("invalid graph emission layout".into());
        }
        let render = Render {
            graph: self,
            names,
            widths,
            zero: format!("0u{width}"),
            ones: format!("u{width}::MAX"),
        };
        let mut left = MAX_WORK;
        render
            .packed(&mut left)
            .or_else(|| render.scalar(&mut left))
            .filter(|s| s.len() <= MAX_SOURCE)
            .ok_or_else(|| "discovered graph exceeds the source expansion budget".into())
    }
}
