//! Scalar coordinates of a signature in parameter, field and index order.
//! Every coordinate keeps its declared type and is exchanged as a [`BigInt`].
use makoto_core::{FnId, IntTy, ParamMode, Program, Ty, TypeDef, TypeId};
use makoto_interp::Value;
use makoto_learn::exact::{Axis, Range};
use num_bigint::BigInt;

enum Node {
    Scalar(usize),
    Array(Vec<Node>),
    Record {
        id: TypeId,
        name: String,
        fields: Vec<(String, Node)>,
    },
}

pub(super) struct Layout {
    params: Vec<Node>,
    result: Node,
    pub inputs: Vec<Ty>,
    pub outputs: Vec<Ty>,
}

pub(super) fn type_name(ty: &Ty) -> &'static str {
    match ty {
        Ty::Bool => "bool",
        Ty::Int(t) => t.name(),
        Ty::BigInt => "BigInt",
        Ty::BigUint => "BigUint",
        _ => unreachable!("checked scalar coordinate"),
    }
}

pub(super) fn range(ty: &Ty) -> Range {
    let (min, max) = match ty {
        Ty::Bool => (Some(0.into()), Some(1.into())),
        Ty::Int(t) => (Some(t.min_big()), Some(t.max_big())),
        Ty::BigUint => (Some(0.into()), None),
        Ty::BigInt => (None, None),
        _ => unreachable!("checked scalar coordinate"),
    };
    Range { min, max }
}

pub(super) fn axis(ty: &Ty) -> Axis {
    let Range { min, max } = range(ty);
    Axis { min, max }
}

/// Machine integers wider than the original `i64` learner accepts.
pub(super) fn wide(ty: &Ty) -> bool {
    ty.is_big() || matches!(ty, Ty::Int(t) if t.bits() > 32)
}

/// Decimal text with JSON booleans for `bool`.
pub(super) fn display(ty: &Ty, n: &BigInt) -> String {
    if *ty == Ty::Bool {
        (*n != BigInt::default()).to_string()
    } else {
        n.to_string()
    }
}

fn scalar(ty: &Ty, n: &BigInt) -> Value {
    match ty {
        Ty::Bool => Value::Bool(*n != BigInt::default()),
        Ty::Int(t) => Value::int_big(n.clone(), *t),
        _ => Value::BigInt(Box::new(n.clone()), *ty == Ty::BigUint),
    }
}

impl Layout {
    /// Up to `limits` input and output coordinates. The caller decides whether
    /// it can honor preconditions.
    pub fn new(p: &Program, id: FnId, limits: (usize, usize)) -> Result<Self, String> {
        let f = p.func(id);
        let mut inputs = Vec::new();
        let mut params = Vec::new();
        for param in &f.params {
            if !matches!(param.mode, ParamMode::Value | ParamMode::Ref) {
                return Err(format!(
                    "{} needs only value and shared reference parameters",
                    f.name
                ));
            }
            let ty = &f.locals[param.local.index()].ty;
            params.push(read(p, ty, &f.name.module, &mut inputs, limits.0, 0)?);
        }
        if inputs.is_empty() {
            return Err(format!("{} needs at least one input", f.name));
        }
        let mut outputs = Vec::new();
        let result = read(p, &f.ret, &f.name.module, &mut outputs, limits.1, 0)?;
        Ok(Self {
            params,
            result,
            inputs,
            outputs,
        })
    }

    /// One parameter per column. Several outputs form a fixed array.
    pub fn columns(inputs: Vec<Ty>, output: Ty, outputs: usize) -> Self {
        Self {
            params: (0..inputs.len()).map(Node::Scalar).collect(),
            result: if outputs == 1 {
                Node::Scalar(0)
            } else {
                Node::Array((0..outputs).map(Node::Scalar).collect())
            },
            inputs,
            outputs: vec![output; outputs],
        }
    }

    pub fn arguments(&self, row: &[BigInt]) -> Vec<Value> {
        assert_eq!(row.len(), self.inputs.len());
        self.params
            .iter()
            .map(|n| n.value(&self.inputs, row))
            .collect()
    }

    pub fn result_value(&self, row: &[BigInt]) -> Value {
        self.result.value(&self.outputs, row)
    }

    pub fn flatten(&self, value: &Value) -> Result<Vec<BigInt>, String> {
        let mut out = Vec::with_capacity(self.outputs.len());
        self.result.flatten(value, &self.outputs, &mut out)?;
        Ok(out)
    }

    /// Places such as `point.x` or `limits[2]` that hold each input.
    pub fn input_paths(&self, names: &[&str]) -> Vec<String> {
        let mut out = Vec::new();
        for (node, name) in self.params.iter().zip(names) {
            node.paths(name, &mut out);
        }
        out
    }

    pub fn output_paths(&self) -> Vec<String> {
        let mut out = Vec::new();
        self.result.paths("result", &mut out);
        out
    }

    /// Rebuild the result from one expression per output coordinate.
    pub fn result(&self, leaves: &[String]) -> String {
        self.result.render(&|i| leaves[i].clone())
    }

    pub fn literals(&self, row: &[BigInt], output: &[BigInt]) -> (Vec<String>, String) {
        let args = self
            .params
            .iter()
            .map(|n| n.render(&|i| display(&self.inputs[i], &row[i])))
            .collect();
        let result = self
            .result
            .render(&|i| display(&self.outputs[i], &output[i]));
        (args, result)
    }
}

fn read(
    p: &Program,
    ty: &Ty,
    module: &str,
    axes: &mut Vec<Ty>,
    limit: usize,
    depth: usize,
) -> Result<Node, String> {
    // Stop before expanding an oversized tree.
    if axes.len() >= limit {
        return Err(format!("expected at most {limit} scalar coordinates"));
    }
    if depth > 32 {
        return Err("expected at most 32 levels of nesting".into());
    }
    match ty {
        Ty::Bool | Ty::Int(_) | Ty::BigInt | Ty::BigUint => {
            axes.push(ty.clone());
            Ok(Node::Scalar(axes.len() - 1))
        }
        Ty::Array(t, n) if *n != 0 => (0..*n)
            .map(|_| read(p, t, module, axes, limit, depth + 1))
            .collect::<Result<_, _>>()
            .map(Node::Array),
        Ty::Struct(id) => {
            let TypeDef::Struct(s) = p.ty(*id) else {
                unreachable!("checked struct")
            };
            if !s.copy || s.linear || s.origin.is_some() || s.fields.is_empty() {
                return Err(format!("expected a nonempty Copy struct, got {}", s.name));
            }
            let name = if s.name.module == module {
                s.name.name.clone()
            } else {
                s.name.to_string()
            };
            let mut fields = Vec::with_capacity(s.fields.len());
            for f in &s.fields {
                let node = read(p, &f.ty, module, axes, limit, depth + 1)?;
                fields.push((f.name.clone(), node));
            }
            Ok(Node::Record {
                id: *id,
                name,
                fields,
            })
        }
        _ => Err(format!(
            "unsupported type {}, expected bool, an integer, a nonempty fixed array or a Copy struct",
            ty.display(p)
        )),
    }
}

impl Node {
    fn value(&self, axes: &[Ty], row: &[BigInt]) -> Value {
        match self {
            Self::Scalar(i) => scalar(&axes[*i], &row[*i]),
            Self::Array(items) => Value::Array(items.iter().map(|x| x.value(axes, row)).collect()),
            Self::Record { id, fields, .. } => Value::Struct(
                *id,
                fields.iter().map(|(_, x)| x.value(axes, row)).collect(),
            ),
        }
    }

    fn flatten(&self, v: &Value, axes: &[Ty], out: &mut Vec<BigInt>) -> Result<(), String> {
        let mismatch = || "interpreter result does not match its declared type".to_string();
        match (self, v) {
            (Self::Scalar(i), v) => {
                let (ty, n) = match v {
                    Value::Bool(b) => (Ty::Bool, BigInt::from(u8::from(*b))),
                    Value::BigInt(n, unsigned) => (Ty::big(*unsigned), (**n).clone()),
                    v => {
                        let (n, t): (BigInt, IntTy) = v.as_big().ok_or_else(mismatch)?;
                        (Ty::Int(t), n)
                    }
                };
                if ty != axes[*i] || !range(&ty).contains(&n) {
                    return Err(mismatch());
                }
                out.push(n);
            }
            (Self::Array(items), Value::Array(xs)) if items.len() == xs.len() => {
                for (item, x) in items.iter().zip(xs) {
                    item.flatten(x, axes, out)?;
                }
            }
            (Self::Record { id, fields, .. }, Value::Struct(actual, xs))
                if id == actual && fields.len() == xs.len() =>
            {
                for ((_, field), x) in fields.iter().zip(xs) {
                    field.flatten(x, axes, out)?;
                }
            }
            _ => return Err(mismatch()),
        }
        Ok(())
    }

    fn paths(&self, path: &str, out: &mut Vec<String>) {
        match self {
            Self::Scalar(_) => out.push(path.to_owned()),
            Self::Array(items) => {
                for (i, item) in items.iter().enumerate() {
                    item.paths(&format!("{path}[{i}]"), out);
                }
            }
            Self::Record { fields, .. } => {
                for (name, field) in fields {
                    field.paths(&format!("{path}.{name}"), out);
                }
            }
        }
    }

    fn render(&self, scalar: &impl Fn(usize) -> String) -> String {
        match self {
            Self::Scalar(i) => scalar(*i),
            Self::Array(items) => {
                let items: Vec<_> = items.iter().map(|x| x.render(scalar)).collect();
                format!("[{}]", items.join(", "))
            }
            Self::Record { name, fields, .. } => {
                let fields: Vec<_> = fields
                    .iter()
                    .map(|(key, x)| format!("{key}: {}", x.render(scalar)))
                    .collect();
                format!("{name} {{ {} }}", fields.join(", "))
            }
        }
    }
}
