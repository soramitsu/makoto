//! Map a checked function signature to scalar coordinates in parameter,
//! field and index order. Keep the layout for both execution and emission.
use makoto_core::{FnId, IntTy, ParamMode, Program, Ty, TypeDef, TypeId};
use makoto_interp::Value;
use makoto_learn::Bounds;
use serde_json::Value as Json;

pub(super) struct Shape {
    params: Vec<Node>,
    result: Node,
    inputs: Vec<Bounds>,
    outputs: Vec<Bounds>,
}

/// Search uses an unsigned offset from each scalar's minimum. Even the full
/// i128 and u128 domains have a representable last offset.
pub(super) struct SearchShape {
    params: Vec<Node>,
    // None denotes a boolean, displayed as a numeric coordinate.
    axes: Vec<Option<IntTy>>,
}

const MAX_SEARCH_INPUTS: usize = 256;

impl SearchShape {
    pub(super) fn new(p: &Program, teacher: FnId) -> Result<Self, String> {
        Shape::check_signature(p, teacher, teacher)?;
        let mut axes = Vec::new();
        let params = Node::parameters(p, teacher, &mut Layout::Search(&mut axes))?;
        Ok(Self { params, axes })
    }

    pub(super) fn maxes(&self) -> Vec<u128> {
        self.axes
            .iter()
            .map(|axis| axis.map_or(1, |ty| u128::MAX >> (128 - ty.bits())))
            .collect()
    }

    pub(super) fn encode(&self, row: &[Json]) -> Result<Vec<u128>, String> {
        if row.len() != self.axes.len() {
            return Err(format!(
                "expected {} input coordinates, got {}",
                self.axes.len(),
                row.len()
            ));
        }
        self.axes
            .iter()
            .zip(row)
            .enumerate()
            .map(|(i, (&axis, value))| {
                offset(axis, value).ok_or_else(|| {
                    let ty = axis.map_or("bool", IntTy::name);
                    format!("coordinate {} needs an exact {ty} value, use decimal strings for large integers", i + 1)
                })
            })
            .collect()
    }

    pub(super) fn arguments(&self, row: &[u128]) -> Vec<Value> {
        assert_eq!(row.len(), self.axes.len());
        let scalar = |i: usize, axis: Option<IntTy>| match axis {
            None => Value::Bool(row[i] != 0),
            Some(IntTy::U128) => Value::int_big(row[i].into(), IntTy::U128),
            Some(ty) => {
                // Adding as an unsigned offset also covers i128::MIN + u128::MAX.
                let value = ty.min().checked_add_unsigned(row[i]).expect("valid offset");
                Value::int(value, ty)
            }
        };
        self.params
            .iter()
            .map(|param| param.value(&scalar))
            .collect()
    }

    pub(super) fn display(&self, row: &[u128]) -> Vec<String> {
        assert_eq!(row.len(), self.axes.len());
        self.axes
            .iter()
            .zip(row)
            .map(|(axis, &offset)| match axis {
                Some(ty) => (ty.min_big() + offset).to_string(),
                None => offset.to_string(),
            })
            .collect()
    }
}

// A JSON number parsed as a float may already have lost low bits.
fn offset(axis: Option<IntTy>, value: &Json) -> Option<u128> {
    if let (None, Json::Bool(b)) = (axis, value) {
        return Some(u128::from(*b));
    }
    if axis == Some(IntTy::U128) {
        return match value {
            Json::Number(n) => n.as_u128(),
            Json::String(s) => s.parse().ok(),
            _ => None,
        };
    }
    let x = match value {
        Json::Number(n) => n.as_i128()?,
        Json::String(s) => s.parse::<i128>().ok()?,
        _ => return None,
    };
    match axis {
        Some(ty) if ty.contains(x) => Some(x.abs_diff(ty.min())),
        None if matches!(x, 0 | 1) => Some(x as u128),
        _ => None,
    }
}

/// Fitting needs signed bounds for source emission. Search records the
/// original types instead, to keep all 128 bits of each coordinate.
enum Layout<'a> {
    Fit(&'a mut Vec<Bounds>, usize),
    Search(&'a mut Vec<Option<IntTy>>),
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
        })
    }

    pub(super) fn check_signature(p: &Program, teacher: FnId, target: FnId) -> Result<(), String> {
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
        for (u, v) in a.params.iter().zip(&b.params) {
            let ty = &b.locals[v.local.index()].ty;
            if u.mode != v.mode || &a.locals[u.local.index()].ty != ty {
                return Err("learning needs matching parameter types and modes".into());
            }
            if !matches!(v.mode, ParamMode::Value | ParamMode::Ref) {
                return Err("learning accepts only values and shared references".into());
            }
        }
        Ok(())
    }

    pub(super) fn inputs(&self) -> Vec<Bounds> {
        self.inputs.clone()
    }

    pub(super) fn outputs(&self) -> Vec<Bounds> {
        self.outputs.clone()
    }

    pub(super) fn arguments(&self, row: &[i64]) -> Vec<Value> {
        assert_eq!(row.len(), self.inputs.len());
        let scalar = |i: usize, axis: Option<IntTy>| match axis {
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
        let mut child = |t: &Ty| Self::read(p, t, module, layout, depth + 1);
        match ty {
            Ty::Bool => {
                match layout {
                    Layout::Fit(bounds, _) => bounds.push(Bounds { min: 0, max: 1 }),
                    Layout::Search(axes) => axes.push(None),
                }
                Ok(Self::Bool(index))
            }
            Ty::Int(t) if wide || t.bits() <= 32 => {
                match layout {
                    Layout::Fit(bounds, _) => bounds.push(Bounds {
                        min: (*t).min() as i64,
                        max: (*t).max() as i64,
                    }),
                    Layout::Search(axes) => axes.push(Some(*t)),
                }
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

    fn value(&self, scalar: &impl Fn(usize, Option<IntTy>) -> Value) -> Value {
        match self {
            Self::Bool(i) => scalar(*i, None),
            Self::Int(i, t) => scalar(*i, Some(*t)),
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
    fn search_offsets_are_exact_through_the_interpreter() {
        let src = b"
            #[derive(Copy)]
            struct Data { active: bool, pair: [i128; 2], count: usize }
            fn read(data: &Data, x: u128) -> u128 { if data.active { x } else { 0 } }
            fn main() {}
        ";
        let p = makoto_front::check_linked_package_as(
            makoto_front::LanguageProfile::V0_2,
            &[("src/main.mkt", src)],
            &makoto_front::Options {
                package: "p".into(),
                granted: None,
            },
            &[],
        )
        .unwrap()
        .program;
        let read = id(&p, "read");
        let shape = SearchShape::new(&p, read).unwrap();
        let high = u128::MAX;
        let count = u128::from(u64::MAX);
        assert_eq!(shape.maxes(), [1, high, high, count, high]);
        let interp = Interpreter::new(&p).unwrap();
        for x in [0, (1 << 127) - 1, 1 << 127, high - 1, high] {
            let row = [1, 0, high, count, x];
            let strings: Vec<Json> = shape.display(&row).into_iter().map(Json::String).collect();
            assert_eq!(shape.encode(&strings).unwrap(), row);
            assert_eq!(
                shape.display(&row),
                [
                    "1".to_string(),
                    i128::MIN.to_string(),
                    i128::MAX.to_string(),
                    count.to_string(),
                    x.to_string(),
                ]
            );
            let args = shape.arguments(&row);
            let Value::Struct(_, fields) = &args[0] else {
                panic!()
            };
            assert_eq!(
                fields,
                &[
                    Value::Bool(true),
                    Value::Array(vec![
                        Value::int(i128::MIN, IntTy::I128),
                        Value::int(i128::MAX, IntTy::I128),
                    ]),
                    Value::int(u64::MAX.into(), IntTy::Usize),
                ]
            );
            let run = interp
                .run_function(read, &args, &[], &mut std::io::sink())
                .unwrap();
            assert_eq!(
                run.outcome,
                Outcome::Returned(Value::int_big(x.into(), IntTy::U128))
            );
        }
        let mid = 1u128 << 127;
        assert_eq!(
            shape.display(&[0, mid - 1, mid, 0, 0]),
            ["0", "-1", "0", "0", "0"]
        );
        let invalid: Json =
            serde_json::from_str("340282366920938463463374607431768211455").unwrap();
        assert_eq!(offset(Some(IntTy::U128), &invalid), None);
        assert_eq!(
            offset(Some(IntTy::I128), &Json::from(high.to_string())),
            None
        );
        assert_eq!(offset(Some(IntTy::U128), &Json::from("-1")), None);
    }

    #[test]
    fn search_pool_checks_every_coordinate_and_rejects_floats() {
        use serde_json::json;
        let p = program("fn mixed(x: bool, y: i8, z: u64) -> u8 { 0 }");
        let shape = SearchShape::new(&p, id(&p, "mixed")).unwrap();
        let encode = |row: Json| shape.encode(row.as_array().unwrap());
        assert_eq!(encode(json!([true, 127, u64::MAX])).unwrap(), shape.maxes());
        for x in [json!(false), json!(0), json!("0")] {
            assert_eq!(encode(json!([x, -128, "0"])).unwrap(), [0, 0, 0]);
        }
        for row in [
            json!([false, 0]),
            json!([false, 0, 0, 0]),
            json!([2, 0, 0]),
            json!([0, 128, 0]),
            json!([0, "-129", 0]),
            json!([0, 0, -1]),
            json!([1, 1.0, 0]),
            json!([1, true, 0]),
            json!([1, 0, "1e3"]),
            json!([1, 0, null]),
        ] {
            assert!(encode(row).is_err());
        }
    }

    #[test]
    fn search_accepts_large_boxes_but_rejects_ineligible_parameters() {
        let p = program(
            "
            fn upper(x: [i64; 256]) -> u8 { 0 }
            fn too_many(x: [i64; 257]) -> u8 { 0 }
            fn mutating(x: &mut u8) -> u8 { x }
            fn positive(x: i8) -> i8 requires x > 0 { x }
            fn mixed(x: i8, y: u16, z: &u64) -> u8 { 0 }
        ",
        );
        let shape = |name| SearchShape::new(&p, id(&p, name));
        assert_eq!(shape("upper").unwrap().maxes(), [u128::from(u64::MAX); 256]);
        for name in ["too_many", "mutating", "positive", "main"] {
            assert!(shape(name).is_err(), "{name}");
        }
        let mixed = shape("mixed").unwrap();
        assert_eq!(mixed.maxes(), [255, 65535, u128::from(u64::MAX)]);
        assert_eq!(mixed.display(&[0, 0, 0]), ["-128", "0", "0"]);
        assert_eq!(
            mixed.arguments(&mixed.maxes()),
            [
                Value::int(127, IntTy::I8),
                Value::int(65535, IntTy::U16),
                Value::int(u64::MAX.into(), IntTy::U64),
            ]
        );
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
