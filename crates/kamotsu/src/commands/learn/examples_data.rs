//! Decode labeled observations without evaluating a Makoto function.
use makoto_base::{digest, DigestKind};
use makoto_core::IntTy;
use serde::Deserialize;
use serde_json::Value;
use std::collections::BTreeMap;
use std::io::Read;
use std::path::Path;

pub(super) struct Examples {
    pub(super) rows: Vec<Vec<i64>>,
    pub(super) labels: Vec<Vec<i64>>,
    // None represents a boolean. Multiple outputs form a homogeneous array.
    pub(super) inputs: Vec<Option<IntTy>>,
    pub(super) outputs: Vec<Option<IntTy>>,
    pub(super) digest: String,
    declared_inputs: bool,
    declared_output: bool,
}

impl Examples {
    // A predeclared target may have a wider domain than the observed values.
    // Honor any explicit types in the file and never coerce booleans.
    pub(super) fn check_types(&self, shape: &super::shape::Shape) -> Result<(), String> {
        for (kind, types, bounds, declared) in [
            ("input", &self.inputs, shape.inputs(), self.declared_inputs),
            (
                "output",
                &self.outputs,
                shape.outputs(),
                self.declared_output,
            ),
        ] {
            if types.len() != bounds.len() {
                return Err(format!(
                    "--examples needs {} {kind} coordinates for this target",
                    bounds.len()
                ));
            }
            for (i, (ty, b)) in types.iter().zip(bounds).enumerate() {
                if ty.is_none() != (b.max == 1)
                    || (declared
                        && ty.is_some_and(|t| t.min() != b.min.into() || t.max() != b.max.into()))
                {
                    return Err(format!("--examples {kind} {i} does not match target type"));
                }
            }
        }
        Ok(())
    }
}

pub(super) fn read(path: &Path) -> Result<Examples, String> {
    const LIMIT: u64 = 16 << 20;
    let mut bytes = Vec::new();
    std::fs::File::open(path)
        .and_then(|f| f.take(LIMIT + 1).read_to_end(&mut bytes))
        .map_err(|e| format!("cannot read --examples {}: {e}", path.display()))?;
    if bytes.len() as u64 > LIMIT {
        return Err("--examples exceeds 16 MiB".into());
    }
    decode(&bytes).map_err(|e| format!("--examples: {e}"))
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Table {
    #[serde(default, deserialize_with = "declared")]
    input_types: Option<Vec<String>>,
    #[serde(default, deserialize_with = "declared")]
    output_type: Option<String>,
    examples: Vec<Row>,
}

// Infer only omitted types. An explicit null is not a type declaration.
fn declared<'de, T: Deserialize<'de>, D: serde::Deserializer<'de>>(
    d: D,
) -> Result<Option<T>, D::Error> {
    T::deserialize(d).map(Some)
}

#[derive(Deserialize)]
#[serde(untagged, deny_unknown_fields)]
enum Row {
    Columns(Vec<Value>),
    Pair {
        #[serde(alias = "input", alias = "x")]
        inputs: Value,
        #[serde(alias = "y")]
        output: Value,
    },
}

fn cells(value: &Value) -> &[Value] {
    match value {
        Value::Array(values) => values,
        scalar => std::slice::from_ref(scalar),
    }
}

impl Row {
    fn split(&self) -> (&[Value], &[Value]) {
        match self {
            Self::Pair { inputs, output } => (cells(inputs), cells(output)),
            Self::Columns(row) => match row.as_slice() {
                [input, output] => (cells(input), cells(output)),
                [inputs @ .., output] => (inputs, cells(output)),
                [] => (&[], &[]),
            },
        }
    }
}

// Every supported integer type contains zero, so including zero in the
// extrema does not change which types can represent a column.
#[derive(Default)]
struct Column {
    boolean: Option<bool>,
    low: i64,
    high: i64,
}

impl Column {
    fn observe(&mut self, value: &Value) -> Result<i64, &'static str> {
        let boolean = value.is_boolean();
        if self.boolean.replace(boolean).is_some_and(|b| b != boolean) {
            return Err("cannot mix booleans and integers");
        }
        if let Value::Bool(b) = value {
            return Ok(i64::from(*b));
        }
        let x = value.as_i64().ok_or("expected an integer or boolean")?;
        self.low = self.low.min(x);
        self.high = self.high.max(x);
        Ok(x)
    }

    fn ty(&self, declared: Option<&str>) -> Result<Option<IntTy>, String> {
        let fits = |ty: &IntTy| ty.contains(self.low.into()) && ty.contains(self.high.into());
        match (self.boolean == Some(true), declared) {
            (true, None | Some("bool")) => return Ok(None),
            (true, Some(name)) => return Err(format!("boolean data requires bool, got {name}")),
            (false, Some("bool")) => return Err("bool requires JSON true or false".into()),
            (false, Some(name)) => {
                let ty = IntTy::from_name(name)
                    .filter(|ty| ty.bits() <= 32)
                    .ok_or_else(|| {
                        format!("unsupported type {name}, expected bool or an 8/16/32-bit integer")
                    })?;
                if fits(&ty) {
                    return Ok(Some(ty));
                }
            }
            (false, None) => {
                // Core lists unsigned types first, in increasing width, then signed.
                if let Some(ty) = IntTy::ALL
                    .into_iter()
                    .filter(|ty| ty.bits() <= 32)
                    .find(fits)
                {
                    return Ok(Some(ty));
                }
            }
        }
        let name = declared.unwrap_or("any 8/16/32-bit integer type");
        Err(format!("integer values do not fit {name}"))
    }
}

fn decode(bytes: &[u8]) -> Result<Examples, String> {
    let table = if bytes.trim_ascii_start().starts_with(b"[") {
        serde_json::from_slice(bytes).map(|examples| Table {
            examples,
            input_types: None,
            output_type: None,
        })
    } else {
        serde_json::from_slice(bytes)
    }
    .map_err(|e| format!("expected an array of input/output pairs or a typed table: {e}"))?;
    let n = table.examples.len();
    if !(1..=65536).contains(&n) {
        return Err("expected 1..=65536 examples".into());
    }
    let (x, y) = table.examples[0].split();
    let (width, count) = (x.len(), y.len());
    if !(1..=16).contains(&width) || !(1..=8).contains(&count) {
        return Err("expected 1..=16 input and 1..=8 output coordinates".into());
    }
    if table.input_types.as_ref().is_some_and(|v| v.len() != width) {
        return Err(format!("expected {width} entries in input_types"));
    }
    let mut columns = Vec::new();
    columns.resize_with(width, Column::default);
    let mut result = Column::default();
    let mut rows = Vec::with_capacity(n);
    let mut labels = Vec::with_capacity(n);
    for (i, example) in table.examples.into_iter().enumerate() {
        let (x, y) = example.split();
        if x.len() != width || y.len() != count {
            return Err(format!("row {i} needs {width} inputs and {count} outputs"));
        }
        let row = columns
            .iter_mut()
            .zip(x)
            .enumerate()
            .map(|(j, (column, v))| {
                column
                    .observe(v)
                    .map_err(|e| format!("row {i}, input {j}: {e}"))
            })
            .collect::<Result<Vec<_>, _>>()?;
        let label = y
            .iter()
            .enumerate()
            .map(|(j, v)| {
                result
                    .observe(v)
                    .map_err(|e| format!("row {i}, output {j}: {e}"))
            })
            .collect::<Result<Vec<_>, _>>()?;
        rows.push(row);
        labels.push(label);
    }
    let mut seen = BTreeMap::new();
    for (i, row) in rows.iter().enumerate() {
        if let Some(previous) = seen.insert(row, i) {
            let reason = if labels[previous] == labels[i] {
                "duplicate input"
            } else {
                "conflicting outputs for the same input"
            };
            return Err(format!("rows {previous} and {i}: {reason}"));
        }
    }
    let inputs = columns
        .iter()
        .enumerate()
        .map(|(j, column)| {
            let declared = table.input_types.as_ref().map(|v| v[j].as_str());
            column.ty(declared).map_err(|e| format!("input {j}: {e}"))
        })
        .collect::<Result<_, _>>()?;
    let output = result
        .ty(table.output_type.as_deref())
        .map_err(|e| format!("output: {e}"))?;
    Ok(Examples {
        rows,
        labels,
        inputs,
        outputs: vec![output; count],
        digest: digest(DigestKind::Source, bytes).to_string(),
        declared_inputs: table.input_types.is_some(),
        declared_output: table.output_type.is_some(),
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn infers_each_input_and_one_output_element_type() {
        let bytes = br#"[
            [0, -1, true, [1, 256]],
            [[255, -129, false], [0, 65536]],
            {"inputs":[1, 2, false], "output":[3, 4]}
        ]"#;
        let table = decode(bytes).unwrap();
        assert_eq!(table.inputs, [Some(IntTy::U8), Some(IntTy::I16), None]);
        assert_eq!(table.outputs, [Some(IntTy::U32); 2]);
        assert_eq!(table.rows[0], [0, -1, 1]);
        assert_eq!(table.labels[1], [0, 65536]);
        assert_eq!(table.digest, digest(DigestKind::Source, bytes).to_string());
    }

    #[test]
    fn honors_declared_types_and_scalar_pairs() {
        let table = decode(
            br#"{"input_types":["i32"], "output_type":"bool",
            "examples":[[0,false], {"input":1,"output":true}, {"x":[2],"y":false}]}"#,
        )
        .unwrap();
        assert_eq!(table.inputs, [Some(IntTy::I32)]);
        assert_eq!(table.outputs, [None]);
        assert_eq!(table.labels, [vec![0], vec![1], vec![0]]);
        let one = decode(b"[[4294967295,-2147483648]]").unwrap();
        assert_eq!(one.inputs, [Some(IntTy::U32)]);
        assert_eq!(one.outputs, [Some(IntTy::I32)]);
    }

    #[test]
    fn enforces_byte_and_row_limits() {
        let scratch = crate::native::WorkDir::create(&std::env::temp_dir()).unwrap();
        let file = scratch.path().join("examples.json");
        std::fs::File::create(&file)
            .unwrap()
            .set_len((16 << 20) + 1)
            .unwrap();
        assert!(read(&file).err().unwrap().contains("16 MiB"));
        let too_many = format!("[{}[0,0]]", "[0,0],".repeat(65536));
        assert!(decode(too_many.as_bytes()).err().unwrap().contains("65536"));
    }

    #[test]
    fn refuses_ambiguous_or_unrepresentable_tables() {
        for invalid in [
            "[]",
            "[[]]",
            "[[1]]",
            "[[1,[]]]",
            "[[[],1]]",
            "[[0,1],[1,2,3]]",
            "[[1,2],[2,[1,2]]]",
            "[[1,2],[1,2]]",
            "[[1,2],[1,3]]",
            "[[true,1],[0,2]]",
            "[[1,[1,false]]]",
            "[[1,2.0]]",
            "[[1,null]]",
            "[[4294967296,0]]",
            "[[-1,0],[2147483648,1]]",
            "[[0,-2147483649]]",
            "[[1,[1,2,3,4,5,6,7,8,9]]]",
            "[[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17]]",
            r#"[{"x":1,"input":2,"y":3}]"#,
            r#"[{"x":1,"y":3,"extra":4}]"#,
            r#"{"input_types":[],"examples":[[1,2]]}"#,
            r#"{"input_types":["u8"],"examples":[[-1,2]]}"#,
            r#"{"output_type":"i8","examples":[[1,128]]}"#,
            r#"{"output_type":"i64","examples":[[1,2]]}"#,
            r#"{"output_type":"bool","examples":[[1,0]]}"#,
            r#"{"output_type":null,"examples":[[1,2]]}"#,
        ] {
            assert!(decode(invalid.as_bytes()).is_err(), "{invalid}");
        }
    }
}
