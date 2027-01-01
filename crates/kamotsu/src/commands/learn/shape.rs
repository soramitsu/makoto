//! Map a checked function signature to scalar coordinates in parameter,
//! field and index order. Keep the layout for both execution and emission.
use makoto_core::{FnId, IntTy, ParamMode, Program, Ty, TypeDef, TypeId};
use makoto_interp::Value;
use makoto_learn::Bounds;

pub(super) struct Shape {
    params: Vec<Node>,
    result: Node,
    inputs: Vec<Bounds>,
    outputs: Vec<Bounds>,
    // The scale special case requires a single by-value u16 parameter.
    channel: bool,
}

const MAX_SEARCH_INPUTS: usize = 256;

// Source fitting and the fixed-width solver only receive bool and machine integers.
fn machine_axis(ty: &Ty) -> Option<IntTy> {
    match ty {
        Ty::Bool => None,
        Ty::Int(t) => Some(*t),
        _ => unreachable!("non-machine coordinate in finite layout"),
    }
}

/// Fitting needs signed bounds for source emission. Search records the
/// original types instead, to keep all 128 bits of each coordinate.
enum Layout<'a> {
    Fit(&'a mut Vec<Bounds>, usize),
    Search(&'a mut Vec<Ty>),
}

enum Node {
    Scalar(usize, Ty),
    Array(Vec<Node>),
    Record {
        id: TypeId,
        name: String,
        fields: Vec<(String, Node)>,
    },
}

impl Shape {
    #[cfg(test)]
    fn new(p: &Program, teacher: FnId, target: FnId) -> Result<Self, String> {
        Self::with_inputs(p, teacher, target, None)
    }

    pub(super) fn is_channel(&self) -> bool {
        self.channel
    }

    pub(super) fn with_inputs(
        p: &Program,
        teacher: FnId,
        target: FnId,
        encoded: Option<Vec<Bounds>>,
    ) -> Result<Self, String> {
        Self::check_signature(p, teacher, target)?;
        let b = p.func(target);
        let mut inputs = Vec::new();
        let params = if encoded.is_none() {
            Node::parameters(p, target, &mut Layout::Fit(&mut inputs, 16))?
        } else {
            Vec::new()
        };
        let mut outputs = Vec::new();
        let result = Node::read(
            p,
            &b.ret,
            &b.name.module,
            &mut Layout::Fit(&mut outputs, 8),
            0,
        )?;
        Ok(Self {
            params,
            result,
            inputs: encoded.unwrap_or(inputs),
            outputs,
            channel: b.params.len() == 1
                && b.params[0].mode == ParamMode::Value
                && b.locals[b.params[0].local.index()].ty == Ty::Int(IntTy::U16)
                && b.ret == Ty::Int(IntTy::U8),
        })
    }

    pub(super) fn check_signature(p: &Program, teacher: FnId, target: FnId) -> Result<(), String> {
        Self::matching_signature(p, teacher, target)?;
        if p.func(target)
            .params
            .iter()
            .any(|v| !matches!(v.mode, ParamMode::Value | ParamMode::Ref))
        {
            return Err("learning accepts only values and shared references in this mode. For mutable transitions use learn --synthesize with --equivalence full-state or --equivalence lean-full-state".into());
        }
        Ok(())
    }

    // The strict state comparison also supports mutable parameters. Fitting
    // and finite-domain checks still require check_signature above.
    pub(super) fn matching_signature(
        p: &Program,
        teacher: FnId,
        target: FnId,
    ) -> Result<(), String> {
        makoto_core::equivalence::matching_signature(p, teacher, target)
    }

    pub(super) fn inputs(&self) -> Vec<Bounds> {
        self.inputs.clone()
    }

    pub(super) fn outputs(&self) -> Vec<Bounds> {
        self.outputs.clone()
    }

    pub(super) fn arguments(&self, row: &[i64]) -> Vec<Value> {
        assert_eq!(row.len(), self.inputs.len());
        let scalar = |i: usize, axis: &Ty| match machine_axis(axis) {
            None => Value::Bool(row[i] != 0),
            Some(ty) => Value::int(row[i].into(), ty),
        };
        self.params
            .iter()
            .map(|param| param.value(&scalar))
            .collect()
    }

    pub(super) fn flatten(&self, value: &Value) -> Result<Vec<i64>, String> {
        let mut out = Vec::with_capacity(self.outputs.len());
        self.result.flatten(value, &mut out)?;
        Ok(out)
    }

    fn input_paths(
        &self,
        names: &[&str],
        scalar: impl Fn(usize, &str, Option<IntTy>) -> String,
    ) -> Vec<String> {
        assert_eq!(names.len(), self.params.len());
        let mut out = Vec::with_capacity(self.inputs.len());
        for (param, name) in self.params.iter().zip(names) {
            param.paths(name, &scalar, &mut out);
        }
        out
    }

    pub(super) fn expressions(&self, names: &[&str]) -> Vec<String> {
        self.input_paths(names, |_, path, ty| match ty {
            None => format!("(if {path} {{ 1i64 }} else {{ 0i64 }})"),
            Some(_) => format!("({path} as i64)"),
        })
    }

    pub(super) fn conditions(&self, names: &[&str], row: &[i64]) -> Vec<String> {
        self.input_paths(names, |i, path, ty| match ty {
            None if row[i] == 0 => format!("!{path}"),
            None => path.to_owned(),
            Some(_) => format!("{path} == {}", row[i]),
        })
    }

    pub(super) fn output_paths(&self) -> Vec<String> {
        let mut paths = Vec::with_capacity(self.outputs.len());
        self.result
            .paths("result", &|_, path, _| path.to_owned(), &mut paths);
        paths
    }

    pub(super) fn literals(&self, row: &[i64], output: &[i64]) -> (Vec<String>, String) {
        let literal = |value: i64, ty: Option<IntTy>| match ty {
            None => (value != 0).to_string(),
            Some(ty) => format!("{value}{ty}"),
        };
        let args = self
            .params
            .iter()
            .map(|param| param.render(&|i, ty| literal(row[i], ty)))
            .collect();
        (args, self.result.render(&|i, ty| literal(output[i], ty)))
    }

    pub(super) fn result(&self, leaves: &[String]) -> String {
        assert_eq!(leaves.len(), self.outputs.len());
        self.result.render(&|i, ty| match ty {
            None => format!("({}) != 0", leaves[i]),
            Some(t) => format!("({}) as {t}", leaves[i]),
        })
    }
}

impl Node {
    fn fit_scalar(bounds: &mut Vec<Bounds>, axis: Option<IntTy>) -> Self {
        let index = bounds.len();
        match axis {
            None => {
                bounds.push(Bounds { min: 0, max: 1 });
                Self::Scalar(index, Ty::Bool)
            }
            Some(ty) => {
                bounds.push(Bounds {
                    min: ty.min() as i64,
                    max: ty.max() as i64,
                });
                Self::Scalar(index, Ty::Int(ty))
            }
        }
    }

    fn parameters(p: &Program, id: FnId, layout: &mut Layout<'_>) -> Result<Vec<Self>, String> {
        let f = p.func(id);
        f.params
            .iter()
            .map(|v| {
                let ty = &f.locals[v.local.index()].ty;
                Self::read(p, ty, &f.name.module, layout, 0)
            })
            .collect()
    }

    fn read(
        p: &Program,
        ty: &Ty,
        module: &str,
        layout: &mut Layout<'_>,
        depth: usize,
    ) -> Result<Self, String> {
        // Reject empty aggregates and stop before expanding an oversized tree.
        let index = match layout {
            Layout::Fit(bounds, limit) if bounds.len() >= *limit => {
                return Err("learning supports at most 16 input and 8 result coordinates".into());
            }
            Layout::Search(axes) if axes.len() >= MAX_SEARCH_INPUTS => {
                return Err(format!(
                    "minimization supports at most {MAX_SEARCH_INPUTS} input coordinates"
                ));
            }
            Layout::Fit(bounds, _) => bounds.len(),
            Layout::Search(axes) => axes.len(),
        };
        if depth > 32 {
            return Err("learning supports up to 32 levels of nesting".into());
        }
        let wide = matches!(layout, Layout::Search(_));
        match (ty, &mut *layout) {
            (Ty::Bool | Ty::Int(_) | Ty::BigInt | Ty::BigUint, Layout::Search(axes)) => {
                axes.push(ty.clone());
                return Ok(Self::Scalar(index, ty.clone()));
            }
            (Ty::Bool, Layout::Fit(bounds, _)) => return Ok(Self::fit_scalar(bounds, None)),
            (Ty::Int(t), Layout::Fit(bounds, _)) if t.bits() <= 32 => {
                return Ok(Self::fit_scalar(bounds, Some(*t)));
            }
            _ => {}
        }
        let mut child = |t: &Ty| Self::read(p, t, module, layout, depth + 1);
        match ty {
            Ty::Array(t, n) if *n != 0 => {
                let items = (0..*n).map(|_| child(t)).collect::<Result<_, _>>()?;
                Ok(Self::Array(items))
            }
            Ty::Struct(id) => {
                let TypeDef::Struct(s) = p.ty(*id) else {
                    unreachable!("checked struct")
                };
                if !s.copy || s.linear || s.origin.is_some() || s.fields.is_empty() {
                    return Err(format!(
                        "learning requires a nonempty named Copy struct, got {}",
                        s.name
                    ));
                }
                let name = if s.name.module == module {
                    s.name.name.clone()
                } else {
                    s.name.to_string()
                };
                let fields = s
                    .fields
                    .iter()
                    .map(|f| Ok((f.name.clone(), child(&f.ty)?)))
                    .collect::<Result<_, String>>()?;
                Ok(Self::Record {
                    id: *id,
                    name,
                    fields,
                })
            }
            _ => {
                let int = if wide {
                    "an integer"
                } else {
                    "an 8/16/32-bit integer"
                };
                Err(format!(
                    "unsupported type {ty:?}, expected bool, {int}, \
                     a nonempty fixed array or a Copy struct"
                ))
            }
        }
    }

    fn value(&self, scalar: &impl Fn(usize, &Ty) -> Value) -> Value {
        match self {
            Self::Scalar(i, t) => scalar(*i, t),
            Self::Array(items) => {
                Value::Array(items.iter().map(|item| item.value(scalar)).collect())
            }
            Self::Record { id, fields, .. } => Value::Struct(
                *id,
                fields
                    .iter()
                    .map(|(_, field)| field.value(scalar))
                    .collect(),
            ),
        }
    }

    fn flatten(&self, v: &Value, out: &mut Vec<i64>) -> Result<(), String> {
        match (self, v) {
            (Self::Scalar(_, Ty::Bool), Value::Bool(x)) => out.push(i64::from(*x)),
            (Self::Scalar(_, Ty::Int(t)), Value::Int(x, ty)) if t == ty && t.contains(*x) => {
                out.push(*x as i64)
            }
            (Self::Array(items), Value::Array(xs)) if items.len() == xs.len() => {
                for (item, x) in items.iter().zip(xs) {
                    item.flatten(x, out)?;
                }
            }
            (Self::Record { id, fields, .. }, Value::Struct(actual, xs))
                if id == actual && fields.len() == xs.len() =>
            {
                for ((_, field), x) in fields.iter().zip(xs) {
                    field.flatten(x, out)?;
                }
            }
            _ => return Err("interpreter result does not match its declared type".into()),
        }
        Ok(())
    }

    fn paths(
        &self,
        path: &str,
        scalar: &impl Fn(usize, &str, Option<IntTy>) -> String,
        out: &mut Vec<String>,
    ) {
        match self {
            Self::Scalar(i, ty) => out.push(scalar(*i, path, machine_axis(ty))),
            Self::Array(items) => {
                for (i, item) in items.iter().enumerate() {
                    item.paths(&format!("{path}[{i}]"), scalar, out);
                }
            }
            Self::Record { fields, .. } => {
                for (name, field) in fields {
                    field.paths(&format!("{path}.{name}"), scalar, out);
                }
            }
        }
    }

    fn render(&self, scalar: &impl Fn(usize, Option<IntTy>) -> String) -> String {
        match self {
            Self::Scalar(i, t) => scalar(*i, machine_axis(t)),
            Self::Array(items) => {
                let values = items
                    .iter()
                    .map(|item| item.render(scalar))
                    .collect::<Vec<_>>();
                format!("[{}]", values.join(", "))
            }
            Self::Record { name, fields, .. } => {
                let values = fields
                    .iter()
                    .map(|(key, field)| format!("{key}: {}", field.render(scalar)))
                    .collect::<Vec<_>>();
                format!("{name} {{ {} }}", values.join(", "))
            }
        }
    }
}
