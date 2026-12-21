//! Owned rows with one to eight channels. Learned lengths are checked per input.
use makoto_core::{IntTy, Program, Ty, TypeDef, TypeId, TypeOrigin};
use makoto_interp::Value;
use makoto_learn::{
    hidden_graph::MAX_OUTPUTS,
    length::{Gate, MAX_COPIES},
};

#[derive(Clone, Copy, Debug)]
pub(super) struct Rows {
    pub width: usize,
    pub array: bool,
    result: Option<TypeId>,
}

impl Rows {
    pub fn read(p: &Program, t: &Ty) -> Option<Self> {
        let (t, result) = if let Ty::Enum(id) = t {
            let TypeDef::Enum(e) = p.ty(*id) else {
                return None;
            };
            let [Ty::Struct(error)] = e.payload(1) else {
                return None;
            };
            let TypeDef::Struct(err) = p.ty(*error) else {
                return None;
            };
            let name = &err.name;
            if e.origin != Some(TypeOrigin::Instance)
                || e.name.module != "prelude"
                || e.variants != ["Ok", "Err"]
                || name.module != "prelude"
                || name.name != "AllocError"
                || !err.fields.is_empty()
                || e.payload(0).len() != 1
            {
                return None;
            }
            (e.payload(0).first()?, Some(*id))
        } else {
            (t, None)
        };
        let Ty::Vec(row) = t else { return None };
        let (width, array) = match row.as_ref() {
            Ty::Int(IntTy::U8) => (1, false),
            Ty::Array(item, n) if **item == Ty::Int(IntTy::U8) => (*n as usize, true),
            _ => return None,
        };
        (1..=MAX_OUTPUTS).contains(&width).then_some(Self {
            width,
            array,
            result,
        })
    }

    pub fn ty(self) -> String {
        if self.array {
            format!("Vec<[u8; {}]>", self.width)
        } else {
            "Vec<u8>".into()
        }
    }

    pub fn fallible(self) -> bool {
        self.result.is_some()
    }

    pub fn failure(self) -> &'static str {
        if self.fallible() {
            "Err(AllocError)"
        } else {
            "vec_new()"
        }
    }

    pub fn success(self, name: &str) -> String {
        if self.fallible() {
            format!("Ok({name})")
        } else {
            name.to_owned()
        }
    }

    pub fn row(self, items: &[String]) -> String {
        debug_assert_eq!(items.len(), self.width);
        if self.array {
            format!("[{}]", items.join(", "))
        } else {
            items[0].clone()
        }
    }

    pub fn flatten(self, value: &Value, n: usize, out: &mut Vec<i64>) -> Result<(), String> {
        let rows = self.unpack(value)?;
        if rows.len() != n {
            return Err(format!("expected {n} node outputs, got {}", rows.len()));
        }
        self.write_rows(rows, out)
    }

    pub fn flatten_learned(
        self,
        value: &Value,
        nodes: usize,
        out: &mut Vec<i64>,
    ) -> Result<(), String> {
        let rows = self.unpack(value)?;
        if rows.len() > nodes * usize::from(MAX_COPIES) {
            return Err("learned lengths allow at most four rows per node".into());
        }
        self.write_rows(rows, out)
    }

    pub fn flatten_sequence(self, value: &Value, out: &mut Vec<i64>) -> Result<(), String> {
        let rows = self.unpack(value)?;
        self.write_rows(rows, out)
    }

    pub(super) fn is_allocation_error(self, value: &Value) -> bool {
        matches!((self.result,value),(Some(id),Value::Variant(actual,1,xs)) if id==*actual && xs.len()==1)
    }

    pub(super) fn unpack(self, value: &Value) -> Result<&[Value], String> {
        let value = match (self.result, value) {
            (Some(id), Value::Variant(actual, 0, xs)) if id == *actual && xs.len() == 1 => &xs[0],
            (Some(_), _) => return Err("node output allocation failed".into()),
            (None, v) => v,
        };
        let Value::Vec(rows, capacity) = value else {
            return Err("expected a vector result".into());
        };
        if rows.len() as u64 > *capacity {
            return Err("invalid vector capacity".into());
        }
        Ok(rows)
    }

    fn write_rows(self, rows: &[Value], out: &mut Vec<i64>) -> Result<(), String> {
        for row in rows {
            let xs = match (self.array, row) {
                (true, Value::Array(xs)) if xs.len() == self.width => xs.as_slice(),
                (false, _) => std::slice::from_ref(row),
                _ => return Err("wrong node output width".into()),
            };
            for elem in xs {
                let Value::Int(v, IntTy::U8) = elem else {
                    return Err("expected byte output".into());
                };
                out.push(*v as i64);
            }
        }
        Ok(())
    }
}

pub(super) fn record_gate(params: &mut serde_json::Value, gate: Gate) {
    params["output_length"] = serde_json::json!("learned");
    params["emission"] = serde_json::json!({"feature":gate.feature, "threshold":gate.threshold,
        "below":gate.below,"above":gate.above});
}

/// Keep the push immediately after its successful reserve. Unrolling the bounded
/// number of copies keeps the generated recursive helper loop-free and eligible
/// for the explicit continuation stack in both execution engines.
pub(super) fn append(
    gate: Gate,
    feature: &str,
    row: &str,
    output: &str,
    failure: &str,
    prefix: &str,
    reserved: Option<&str>,
) -> String {
    use std::fmt::Write;
    let pushes = |count: u8| {
        let mut code = String::new();
        for i in 0..count {
            if let Some(n) = reserved {
                writeln!(code, "if {output}.len() >= {n} {{return {failure};}}").unwrap();
            } else {
                writeln!(
                    code,
                    "let {prefix}space{i} = vec_try_reserve(&mut {output},1);
                    if !{prefix}space{i} {{return {failure};}}"
                )
                .unwrap();
            }
            writeln!(code, "vec_push(&mut {output},{row});").unwrap();
        }
        code
    };
    if gate.below == gate.above {
        return pushes(gate.below);
    }
    let cut = gate.threshold;
    let below = pushes(gate.below);
    let above = pushes(gate.above);
    if below.is_empty() {
        format!("if {feature} >= {cut} {{ {above} }}")
    } else if above.is_empty() {
        format!("if {feature} < {cut} {{ {below} }}")
    } else {
        format!("if {feature} < {cut} {{ {below} }} else {{ {above} }}")
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn byte(x: i128) -> Value {
        Value::int(x, IntTy::U8)
    }

    #[test]
    fn sequence_labels_can_cross_byte_boundaries() {
        let rows = Rows {
            width: 1,
            array: false,
            result: None,
        };
        let value = |n| Value::Vec(vec![byte(8); n], n as u64);
        let mut out = vec![];
        rows.flatten_sequence(&value(255), &mut out).unwrap();
        assert_eq!(out, vec![8; 255]);
        rows.flatten_sequence(&value(256), &mut out).unwrap();
        assert_eq!(out.len(), 511);
        assert!(rows.flatten_learned(&value(255), 1, &mut out).is_err());
        rows.flatten_sequence(&value(0), &mut out).unwrap();
    }

    #[test]
    fn fallible_predictions_require_success_and_exact_row_shape() {
        let id = TypeId(2);
        let rows = Rows {
            width: 2,
            array: true,
            result: Some(id),
        };
        let ok = |xs: Vec<Value>| Value::Variant(id, 0, vec![Value::Vec(xs, 8)]);
        let value = ok(vec![
            Value::Array(vec![byte(4), byte(7)]),
            Value::Array(vec![byte(8), byte(10)]),
        ]);
        let mut labels = vec![];
        rows.flatten(&value, 2, &mut labels).unwrap();
        assert_eq!(labels, [4, 7, 8, 10]);
        for n in [0, 1, 3] {
            assert!(rows.flatten(&value, n, &mut vec![]).is_err());
        }
        assert!(rows.flatten(&ok(vec![byte(8)]), 1, &mut vec![]).is_err());
        assert!(rows
            .flatten(&ok(vec![Value::Array(vec![byte(8)])]), 1, &mut vec![])
            .is_err());
        assert!(rows
            .flatten(&Value::Variant(id, 1, vec![]), 1, &mut vec![])
            .is_err());
        assert!(rows.flatten(&ok(vec![]), 0, &mut vec![]).is_ok());
    }
}
