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
}

enum Node {
    Bool(usize),
    Int(usize, IntTy),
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

    pub(super) fn with_inputs(
        p: &Program,
        teacher: FnId,
        target: FnId,
        encoded: Option<Vec<Bounds>>,
    ) -> Result<Self, String> {
        let (a, b) = (p.func(teacher), p.func(target));
        if !a.requires.is_empty() || !b.requires.is_empty() {
            return Err("general learning needs functions without preconditions".into());
        }
        if a.ret != b.ret || a.params.len() != b.params.len() {
            return Err("learning needs matching parameter and result types".into());
        }
        if a.params.is_empty() {
            return Err("learning needs at least one input".into());
        }
        let mut inputs = Vec::new();
        let mut params = Vec::new();
        for (u, v) in a.params.iter().zip(&b.params) {
            let ty = &b.locals[v.local.index()].ty;
            if u.mode != v.mode || &a.locals[u.local.index()].ty != ty {
                return Err("learning needs matching parameter types and modes".into());
            }
            if !matches!(v.mode, ParamMode::Value | ParamMode::Ref) {
                return Err("learning accepts only values and shared references".into());
            }
            if encoded.is_none() {
                params.push(Node::read(p, ty, &b.name.module, &mut inputs, 16, 0)?);
            }
        }
        let mut outputs = Vec::new();
        let result = Node::read(p, &b.ret, &b.name.module, &mut outputs, 8, 0)?;
        Ok(Self {
            params,
            result,
            inputs: encoded.unwrap_or(inputs),
            outputs,
        })
    }

    pub(super) fn inputs(&self) -> Vec<Bounds> {
        self.inputs.clone()
    }

    pub(super) fn outputs(&self) -> Vec<Bounds> {
        self.outputs.clone()
    }

    pub(super) fn arguments(&self, row: &[i64]) -> Vec<Value> {
        assert_eq!(row.len(), self.inputs.len());
        self.params.iter().map(|param| param.value(row)).collect()
    }

    pub(super) fn flatten(&self, value: &Value) -> Result<Vec<i64>, String> {
        let mut out = Vec::with_capacity(self.outputs.len());
        self.result.flatten(value, &mut out)?;
        Ok(out)
    }

    pub(super) fn expressions(&self, names: &[&str]) -> Vec<String> {
        assert_eq!(names.len(), self.params.len());
        let mut out = Vec::with_capacity(self.inputs.len());
        for (param, name) in self.params.iter().zip(names) {
            param.expressions(name, &mut out);
        }
        out
    }

    pub(super) fn result(&self, leaves: &[String]) -> String {
        assert_eq!(leaves.len(), self.outputs.len());
        self.result.render(leaves)
    }
}

impl Node {
    fn read(
        p: &Program,
        ty: &Ty,
        module: &str,
        bounds: &mut Vec<Bounds>,
        limit: usize,
        depth: usize,
    ) -> Result<Self, String> {
        // Reject empty aggregates and stop before expanding an oversized tree.
        if bounds.len() >= limit {
            return Err("learning supports at most 16 input and 8 result coordinates".into());
        }
        if depth > 32 {
            return Err("learning supports up to 32 levels of nesting".into());
        }
        let index = bounds.len();
        let mut child = |t: &Ty| Self::read(p, t, module, bounds, limit, depth + 1);
        match ty {
            Ty::Bool => {
                bounds.push(Bounds { min: 0, max: 1 });
                Ok(Self::Bool(index))
            }
            Ty::Int(t) if t.bits() <= 32 => {
                bounds.push(Bounds {
                    min: (*t).min() as i64,
                    max: (*t).max() as i64,
                });
                Ok(Self::Int(index, *t))
            }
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
            _ => Err(format!(
                "unsupported type {ty:?}, expected bool, an 8/16/32-bit integer, \
                 a nonempty fixed array or a Copy struct"
            )),
        }
    }

    fn value(&self, row: &[i64]) -> Value {
        match self {
            Self::Bool(i) => Value::Bool(row[*i] != 0),
            Self::Int(i, t) => Value::int(row[*i].into(), *t),
            Self::Array(items) => Value::Array(items.iter().map(|item| item.value(row)).collect()),
            Self::Record { id, fields, .. } => Value::Struct(
                *id,
                fields.iter().map(|(_, field)| field.value(row)).collect(),
            ),
        }
    }

    fn flatten(&self, v: &Value, out: &mut Vec<i64>) -> Result<(), String> {
        match (self, v) {
            (Self::Bool(_), Value::Bool(x)) => out.push(i64::from(*x)),
            (Self::Int(_, t), Value::Int(x, ty)) if t == ty && t.contains(*x) => {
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

    fn expressions(&self, path: &str, out: &mut Vec<String>) {
        match self {
            Self::Bool(_) => out.push(format!("(if {path} {{ 1i64 }} else {{ 0i64 }})")),
            Self::Int(..) => out.push(format!("({path} as i64)")),
            Self::Array(items) => {
                for (i, item) in items.iter().enumerate() {
                    item.expressions(&format!("{path}[{i}]"), out);
                }
            }
            Self::Record { fields, .. } => {
                for (name, field) in fields {
                    field.expressions(&format!("{path}.{name}"), out);
                }
            }
        }
    }

    fn render(&self, leaves: &[String]) -> String {
        match self {
            Self::Bool(i) => format!("({}) != 0", leaves[*i]),
            Self::Int(i, t) => format!("({}) as {t}", leaves[*i]),
            Self::Array(items) => {
                let values = items
                    .iter()
                    .map(|item| item.render(leaves))
                    .collect::<Vec<_>>();
                format!("[{}]", values.join(", "))
            }
            Self::Record { name, fields, .. } => {
                let values = fields
                    .iter()
                    .map(|(key, field)| format!("{key}: {}", field.render(leaves)))
                    .collect::<Vec<_>>();
                format!("{name} {{ {} }}", values.join(", "))
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use makoto_interp::{Interpreter, Outcome};

    fn program(src: &str) -> Program {
        let source = format!("{src}\nfn main() {{}}");
        let opts = makoto_front::Options {
            package: "p".into(),
            granted: None,
        };
        makoto_front::check_package(&[("src/main.mkt", source.as_bytes())], &opts)
            .unwrap()
            .program
    }

    fn id(p: &Program, name: &str) -> FnId {
        FnId(p.fns.iter().position(|f| f.name.name == name).unwrap() as u32)
    }

    #[test]
    fn nested_records_round_trip_through_emitted_source_and_interpreter() {
        let declarations = "
            #[derive(Copy)]
            struct Pair { coords: [i8; 2] }
            #[derive(Copy)]
            struct Data { active: bool, pair: Pair, high: u32 }
            fn first(x: &Data, n: u16) -> Data { x }
            fn second(y: &Data, z: u16) -> Data { y }
        ";
        let p = program(declarations);
        let shape = Shape::new(&p, id(&p, "first"), id(&p, "second")).unwrap();
        assert_eq!(
            shape.inputs(),
            vec![
                Bounds { min: 0, max: 1 },
                Bounds {
                    min: -128,
                    max: 127
                },
                Bounds {
                    min: -128,
                    max: 127
                },
                Bounds {
                    min: 0,
                    max: u32::MAX.into()
                },
                Bounds {
                    min: 0,
                    max: u16::MAX.into()
                },
            ]
        );
        assert_eq!(shape.outputs(), shape.inputs()[..4]);
        let mut expressions = shape.expressions(&["y", "z"]);
        assert_eq!(expressions.pop().unwrap(), "(z as i64)");
        let reconstructed = shape.result(&expressions);
        let p = program(&declarations.replace("{ y }", &format!("{{ {reconstructed} }}")));
        let interp = Interpreter::new(&p).unwrap();
        for active in [0, 1] {
            let row = [active, -128, 127, u32::MAX.into(), 512];
            let args = shape.arguments(&row);
            let run = interp
                .run_function(id(&p, "second"), &args, &[], &mut std::io::sink())
                .unwrap();
            assert_eq!(run.outcome, Outcome::Returned(args[0].clone()));
            assert_eq!(shape.flatten(&args[0]).unwrap(), row[..4]);
            assert!(shape.flatten(&args[1]).is_err());
        }
    }

    #[test]
    fn rejects_non_cartesian_domains_and_mismatched_or_oversized_layouts() {
        let p = program(
            "
            fn maximum(x: [u8; 16]) -> [u8; 8] { [0; 8] }
            fn too_many(x: [u8; 17]) -> u8 { 0 }
            fn many_outputs(x: u8) -> [u8; 9] { [0; 9] }
            fn mutating(x: &mut u8) -> u8 { x }
            fn wide(x: u64) -> u64 { x }
            fn positive(x: i8) -> i8 requires x > 0 { x }
            fn scalar(x: u8) -> u8 { x }
            fn shared(x: &u8) -> u8 { x }
        ",
        );
        let pair = |a, b| Shape::new(&p, id(&p, a), id(&p, b));
        assert!(pair("maximum", "maximum").is_ok());
        assert!(pair("scalar", "shared").is_err());
        for name in [
            "too_many",
            "many_outputs",
            "mutating",
            "wide",
            "positive",
            "main",
        ] {
            assert!(pair(name, name).is_err(), "{name}");
        }
    }
}
