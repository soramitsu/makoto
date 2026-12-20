//! Count complete domains before constructing any inputs. Each block has
//! a bijection from ranks 0..count to the arguments of a given size.
use super::super::recursive::{layout, Layout, Root};
use makoto_core::{FnId, IntTy, ParamMode, Program, Ty};
use makoto_interp::Value;
use makoto_learn::feature_graph::MAX_CHANNELS;
use serde::{Deserialize, Serialize};
use serde_json::{json, Value as Json};
use std::collections::BTreeSet;

const MAX_SIZE: usize = 16;
const MAX_CASES: usize = 65_536;

#[derive(Deserialize, Serialize)]
#[serde(tag = "kind", rename_all = "lowercase", deny_unknown_fields)]
pub(super) enum Domain {
    Graph {
        max_nodes: usize,
        max_edges: usize,
        values: Vec<i64>,
    },
    Tree {
        max_nodes: usize,
        values: Vec<i64>,
    },
}

impl Domain {
    pub(super) fn validate(&self) -> Result<(), String> {
        let (max_nodes, values) = match self {
            Self::Graph {
                max_nodes,
                max_edges,
                values,
            } => {
                if *max_edges > MAX_SIZE || values.iter().any(|&x| u8::try_from(x).is_err()) {
                    return Err(format!(
                        "graph equivalence needs 0..={MAX_SIZE} edges and byte values"
                    ));
                }
                (max_nodes, values)
            }
            Self::Tree { max_nodes, values } => (max_nodes, values),
        };
        if !(1..=MAX_SIZE).contains(max_nodes)
            || !(1..=256).contains(&values.len())
            || values.iter().collect::<BTreeSet<_>>().len() != values.len()
        {
            return Err(format!(
                "equivalence needs 1..={MAX_SIZE} nodes and 1..=256 distinct values"
            ));
        }
        Ok(())
    }

    pub(super) fn plan(&self, p: &Program, id: FnId) -> Result<Plan<'_>, String> {
        self.validate()?;
        let mut blocks = vec![];
        let (kind, values) = match self {
            Self::Graph {
                max_nodes,
                max_edges,
                values,
            } => {
                let f = p.func(id);
                let columns = f
                    .params
                    .iter()
                    .map(|a| match (&a.mode, &f.locals[a.local.index()].ty) {
                        (ParamMode::Ref, Ty::Slice(t)) => match **t {
                            Ty::Int(i) => Ok(i),
                            _ => Err("expected integer graph columns"),
                        },
                        _ => Err("graph equivalence needs shared slices without a root"),
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                let nodes = columns.iter().take_while(|&&t| t == IntTy::U8).count();
                let tail = columns[nodes..]
                    .strip_prefix(&[IntTy::U32, IntTy::U32])
                    .ok_or("graph equivalence needs source and destination columns")?;
                if !(1..=MAX_CHANNELS).contains(&nodes)
                    || tail.len() > MAX_CHANNELS
                    || tail.iter().any(|&t| t != IntTy::U8)
                {
                    return Err("unsupported graph feature columns".into());
                }
                // Every ordered edge has two independent endpoints. Hence
                // loops, parallel edges and edge order are all represented.
                for n in 1..=*max_nodes {
                    for m in 0..=*max_edges {
                        let features = n * nodes + m * tail.len();
                        let count = values
                            .len()
                            .saturating_pow(features as u32)
                            .saturating_mul(n.saturating_pow(2 * m as u32));
                        blocks.push(Block { n, m, count });
                    }
                }
                (
                    Kind::Graph {
                        nodes,
                        edges: tail.len(),
                    },
                    values,
                )
            }
            Self::Tree { max_nodes, values } => {
                let layout = layout(p, id)
                    .filter(|l| l.root == Root::Direct)
                    .ok_or("tree equivalence needs one borrowed recursive record")?;
                let mut payload = 1usize;
                for (i, (name, ty)) in layout.fields.iter().enumerate() {
                    if layout.links.contains(&i) {
                        continue;
                    }
                    let choices = match ty {
                        Ty::Bool => 2,
                        Ty::Int(t)
                            if t.bits() <= 32
                                && values.iter().all(|&v| {
                                    ((*t).min()..=(*t).max()).contains(&i128::from(v))
                                }) =>
                        {
                            values.len()
                        }
                        _ => {
                            return Err(format!(
                                "unsupported field or out-of-range equivalence value for {name}"
                            ))
                        }
                    };
                    payload = payload.saturating_mul(choices);
                }
                // counts[0] is the single absent link. For binary nodes,
                // sum over every split of n-1 descendants, including zero.
                let mut counts = vec![1usize];
                for n in 1..=*max_nodes {
                    let children = if layout.links.len() == 1 {
                        counts[n - 1]
                    } else {
                        (0..n)
                            .map(|l| counts[l].saturating_mul(counts[n - 1 - l]))
                            .fold(0usize, usize::saturating_add)
                    };
                    let count = payload.saturating_mul(children);
                    counts.push(count);
                    blocks.push(Block { n, m: 0, count });
                }
                (Kind::Tree { layout, counts }, values)
            }
        };
        // Saturated intermediate values are always above the permitted
        // size, and are rejected before any rank arithmetic or execution.
        let count = blocks.iter().fold(0usize, |a, b| a.saturating_add(b.count));
        if !(1..=MAX_CASES).contains(&count) {
            return Err(format!(
                "equivalence exceeds {MAX_CASES} inputs, reduce the domain"
            ));
        }
        Ok(Plan {
            kind,
            values,
            blocks,
            count,
        })
    }
}

struct Block {
    n: usize,
    m: usize,
    count: usize,
}
enum Kind {
    Graph { nodes: usize, edges: usize },
    Tree { layout: Layout, counts: Vec<usize> },
}
pub(super) struct Plan<'a> {
    kind: Kind,
    values: &'a [i64],
    blocks: Vec<Block>,
    pub(super) count: usize,
}

fn digit(rank: &mut usize, radix: usize) -> usize {
    let d = *rank % radix;
    *rank /= radix;
    d
}

impl Plan<'_> {
    pub(super) fn cases(&self) -> impl Iterator<Item = Vec<Value>> + '_ {
        self.blocks.iter().flat_map(move |b| {
            (0..b.count).map(move |mut rank| match &self.kind {
                Kind::Graph { nodes, edges } => {
                    let mut args = vec![];
                    let mut column = |ty, len| {
                        Value::Array(
                            (0..len)
                                .map(|_| {
                                    let v = if ty == IntTy::U32 {
                                        digit(&mut rank, b.n) as i128
                                    } else {
                                        i128::from(self.values[digit(&mut rank, self.values.len())])
                                    };
                                    Value::int(v, ty)
                                })
                                .collect(),
                        )
                    };
                    for _ in 0..*nodes {
                        args.push(column(IntTy::U8, b.n));
                    }
                    for _ in 0..2 {
                        args.push(column(IntTy::U32, b.m));
                    }
                    for _ in 0..*edges {
                        args.push(column(IntTy::U8, b.m));
                    }
                    debug_assert_eq!(rank, 0);
                    args
                }
                Kind::Tree { layout, counts } => vec![node(layout, counts, self.values, b.n, rank)],
            })
        })
    }

    /// Render counterexamples in the format accepted by --inputs.
    pub(super) fn describe(&self, args: &[Value]) -> Json {
        match &self.kind {
            Kind::Graph { nodes, edges } => {
                let matrix = |columns: &[Value]| {
                    let Value::Array(first) = &columns[0] else {
                        unreachable!()
                    };
                    (0..first.len())
                        .map(|i| {
                            columns
                                .iter()
                                .map(|v| {
                                    let Value::Array(xs) = v else { unreachable!() };
                                    let Value::Int(n, _) = xs[i] else {
                                        unreachable!()
                                    };
                                    n as i64
                                })
                                .collect::<Vec<_>>()
                        })
                        .collect::<Vec<_>>()
                };
                let mut value = json!({"nodes":matrix(&args[..*nodes]),"edges":matrix(&args[*nodes..*nodes+2])});
                if *edges > 0 {
                    value["edge_features"] = json!(matrix(&args[*nodes + 2..]));
                }
                value
            }
            Kind::Tree { layout, .. } => describe_tree(layout, &args[0]),
        }
    }
}

fn node(layout: &Layout, counts: &[usize], values: &[i64], n: usize, mut rank: usize) -> Value {
    let mut fields = layout
        .fields
        .iter()
        .map(|(_, ty)| match ty {
            Ty::Int(t) => Value::int(i128::from(values[digit(&mut rank, values.len())]), *t),
            Ty::Bool => Value::Bool(digit(&mut rank, 2) != 0),
            _ => Value::Option(None),
        })
        .collect::<Vec<_>>();
    let child = |size, index| {
        if size == 0 {
            Value::Option(None)
        } else {
            Value::Option(Some(Box::new(Value::Box(Box::new(node(
                layout, counts, values, size, index,
            ))))))
        }
    };
    if layout.links.len() == 1 {
        fields[layout.links[0]] = child(n - 1, rank);
    } else {
        // Each block represents counts[left] × counts[right] assignments.
        let mut left = 0;
        while rank >= counts[left] * counts[n - 1 - left] {
            rank -= counts[left] * counts[n - 1 - left];
            left += 1;
        }
        fields[layout.links[0]] = child(left, rank % counts[left]);
        fields[layout.links[1]] = child(n - 1 - left, rank / counts[left]);
    }
    Value::Struct(layout.id, fields)
}

fn describe_tree(layout: &Layout, v: &Value) -> Json {
    match v {
        Value::Struct(_, fields) => layout
            .fields
            .iter()
            .zip(fields)
            .map(|((name, _), v)| (name.clone(), describe_tree(layout, v)))
            .collect(),
        Value::Option(None) => Json::Null,
        Value::Option(Some(v)) | Value::Box(v) => describe_tree(layout, v),
        Value::Int(n, _) => json!(*n as i64),
        Value::Bool(b) => json!(b),
        _ => unreachable!(),
    }
}
