//! Read exact integers from JSON. Keep each number's original digits instead
//! of the parser's `f64` or 64-bit value.
use super::layout::{range, type_name, wide};
use makoto_core::{IntTy, Ty};
use num_bigint::BigInt;
use serde::de::IgnoredAny;
use serde::Deserialize;
use std::collections::BTreeMap;
use std::path::Path;

/// `2^200000` has 60206 digits. A longer token is more likely a broken file.
const MAX_DIGITS: usize = 65536;
const MAX_BYTES: u64 = 16 << 20;
const MAX_ROWS: usize = 65536;

#[derive(Clone, Debug, PartialEq)]
pub(super) enum Cell {
    Bool(bool),
    Int { value: BigInt, quoted: bool },
}

/// The original text of one JSON value, checked when it was read. The parser's
/// own raw values need a feature that also changes how it reads certificates.
#[derive(Clone)]
pub(super) struct Raw(Box<str>);

impl Raw {
    fn new(text: &str) -> Result<Self, String> {
        serde_json::from_str::<IgnoredAny>(text).map_err(|e| e.to_string())?;
        Ok(Self::part(text))
    }

    fn part(text: &str) -> Self {
        Self(text.trim_matches([' ', '\t', '\n', '\r']).into())
    }

    fn get(&self) -> &str {
        &self.0
    }

    /// The elements or entries between the outer brackets.
    fn members(&self) -> Vec<Self> {
        let inner = Self::part(&self.0[1..self.0.len() - 1]);
        if inner.0.is_empty() {
            Vec::new()
        } else {
            inner.split(b',')
        }
    }

    /// Split at a separator outside strings and nested values.
    fn split(&self, separator: u8) -> Vec<Self> {
        let (mut parts, mut start, mut depth) = (Vec::new(), 0, 0);
        let (mut quoted, mut escaped) = (false, false);
        for (i, byte) in self.0.bytes().enumerate() {
            match byte {
                _ if escaped => escaped = false,
                b'\\' => escaped = true,
                b'"' => quoted = !quoted,
                _ if quoted => {}
                b'[' | b'{' => depth += 1,
                b']' | b'}' => depth -= 1,
                _ if byte == separator && depth == 0 => {
                    parts.push(Self::part(&self.0[start..i]));
                    start = i + 1;
                }
                _ => {}
            }
        }
        parts.push(Self::part(&self.0[start..]));
        parts
    }
}

/// The fields of an object without repeated keys.
fn fields(raw: &Raw) -> Result<BTreeMap<String, Raw>, String> {
    let mut all = BTreeMap::new();
    for entry in raw.members() {
        let [name, value] = <[Raw; 2]>::try_from(entry.split(b':'))
            .map_err(|_| "expected an object".to_string())?;
        let key: String = parse(&name)?;
        if all.insert(key.clone(), value).is_some() {
            return Err(format!("repeated key `{key}`"));
        }
    }
    Ok(all)
}

fn starts(raw: &Raw, byte: u8) -> bool {
    raw.get().as_bytes().first() == Some(&byte)
}

fn parse<'a, T: Deserialize<'a>>(raw: &'a Raw) -> Result<T, String> {
    serde_json::from_str(raw.get()).map_err(|e| e.to_string())
}

pub(super) fn items(raw: &Raw) -> Result<Vec<Raw>, String> {
    if starts(raw, b'[') {
        Ok(raw.members())
    } else {
        Err("expected an array".into())
    }
}

fn shown(text: &str) -> String {
    if text.chars().count() > 40 {
        format!("{}...", text.chars().take(40).collect::<String>())
    } else {
        text.to_owned()
    }
}

pub(super) fn cell(raw: &Raw) -> Result<Cell, String> {
    let text = raw.get();
    let quoted = starts(raw, b'"');
    let digits = match text {
        "true" => return Ok(Cell::Bool(true)),
        "false" => return Ok(Cell::Bool(false)),
        _ if quoted => parse::<String>(raw)?,
        _ => text.to_owned(),
    };
    if digits.len() > MAX_DIGITS {
        return Err(format!("an integer has more than {MAX_DIGITS} digits"));
    }
    if let Some(value) = super::super::options::decimal(&digits) {
        return Ok(Cell::Int { value, quoted });
    }
    let number = text.starts_with(|c: char| c == '-' || c.is_ascii_digit());
    Err(if number {
        format!(
            "{} is not an exact integer. Write all of its digits, in a string if a tool rounds large numbers",
            shown(text)
        )
    } else {
        format!(
            "expected an integer, a decimal string or a boolean, got {}",
            shown(text)
        )
    })
}

/// A scalar stands for a row with one coordinate.
fn cells(raw: &Raw) -> Result<Vec<Cell>, String> {
    if starts(raw, b'[') {
        items(raw)?.iter().map(cell).collect()
    } else {
        Ok(vec![cell(raw)?])
    }
}

/// Coordinates for declared types. `0` and `1` also stand for booleans, as in
/// the other input rows that learn accepts.
pub(super) fn typed(types: &[Ty], raw: &Raw) -> Result<Vec<BigInt>, String> {
    let row = cells(raw)?;
    if row.len() != types.len() {
        return Err(format!(
            "expected {} input coordinates, got {}",
            types.len(),
            row.len()
        ));
    }
    row.into_iter()
        .zip(types)
        .enumerate()
        .map(|(i, (cell, ty))| {
            let value = match cell {
                Cell::Bool(b) if *ty == Ty::Bool => BigInt::from(u8::from(b)),
                Cell::Int { value, .. } => value,
                Cell::Bool(_) => {
                    return Err(format!("coordinate {} needs {}", i + 1, type_name(ty)))
                }
            };
            if !range(ty).contains(&value) {
                return Err(format!(
                    "coordinate {} is outside the range of {}",
                    i + 1,
                    type_name(ty)
                ));
            }
            Ok(value)
        })
        .collect()
}

fn read(path: &Path, flag: &str) -> Result<Raw, String> {
    use std::io::Read;
    let mut bytes = Vec::new();
    std::fs::File::open(path)
        .and_then(|f| f.take(MAX_BYTES + 1).read_to_end(&mut bytes))
        .map_err(|e| format!("cannot read {flag} {}: {e}", path.display()))?;
    if bytes.len() as u64 > MAX_BYTES {
        return Err(format!("{flag} exceeds 16 MiB"));
    }
    let text = std::str::from_utf8(&bytes).map_err(|e| e.to_string());
    text.and_then(Raw::new)
        .map_err(|e| format!("invalid {flag} JSON: {e}"))
}

/// Distinct input rows for functions with these coordinate types.
pub(super) fn rows(path: &Path, types: &[Ty]) -> Result<Vec<Vec<BigInt>>, String> {
    let raw = read(path, "--inputs")?;
    let rows = items(&raw).map_err(|e| format!("--inputs: {e} of rows"))?;
    if !(1..=MAX_ROWS).contains(&rows.len()) {
        return Err(format!("--inputs needs 1..={MAX_ROWS} rows"));
    }
    let rows = rows
        .iter()
        .enumerate()
        .map(|(i, row)| typed(types, row).map_err(|e| format!("input row {i}: {e}")))
        .collect::<Result<Vec<_>, _>>()?;
    let mut seen = BTreeMap::new();
    for (i, row) in rows.iter().enumerate() {
        if let Some(first) = seen.insert(row, i) {
            return Err(format!("duplicate --inputs rows {first} and {i}"));
        }
    }
    Ok(rows)
}

pub(super) fn row(text: &str, types: &[Ty]) -> Result<Vec<BigInt>, String> {
    let raw = Raw::new(text).map_err(|e| format!("invalid --input JSON: {e}"))?;
    typed(types, &raw).map_err(|e| format!("--input: {e}"))
}

/// One `[min, max]` pair per coordinate. `null` leaves a side open.
pub(super) fn bounds(text: &str, types: &[Ty]) -> Result<Vec<super::Axis>, String> {
    let expected = || "--bounds expects a JSON array of [min, max] pairs".to_string();
    let raw = Raw::new(text).map_err(|_| expected())?;
    let pairs = items(&raw).map_err(|_| expected())?;
    if pairs.len() != types.len() {
        return Err(format!("expected {} pairs in --bounds", types.len()));
    }
    pairs
        .iter()
        .zip(types)
        .enumerate()
        .map(|(i, (pair, ty))| {
            let pair = items(pair).map_err(|_| expected())?;
            let [low, high] = pair.as_slice() else {
                return Err(expected());
            };
            let end = |raw: &Raw, default: Option<BigInt>| {
                if raw.get() == "null" {
                    return Ok(default);
                }
                let value = typed(std::slice::from_ref(ty), raw);
                value
                    .map(|mut v| v.pop())
                    .map_err(|e| format!("--bounds pair {i}: {e}"))
            };
            let whole = range(ty);
            let axis = super::Axis {
                min: end(low, whole.min)?,
                max: end(high, whole.max)?,
            };
            if axis.is_empty() {
                return Err(format!(
                    "--bounds pair {i}: the minimum exceeds the maximum"
                ));
            }
            Ok(axis)
        })
        .collect()
}

/// A labeled table before choosing its types.
pub(super) struct Table {
    input_types: Option<Vec<String>>,
    output_type: Option<String>,
    rows: Vec<(Vec<Raw>, Vec<Raw>)>,
    pub digest: String,
}

/// Typed observations, with multiple outputs of one type.
pub(super) struct Examples {
    pub inputs: Vec<Ty>,
    pub output: Ty,
    pub rows: Vec<Vec<BigInt>>,
    pub labels: Vec<Vec<BigInt>>,
}

fn side(raw: &Raw) -> Result<Vec<Raw>, String> {
    if starts(raw, b'[') {
        items(raw)
    } else {
        Ok(vec![raw.clone()])
    }
}

fn example(raw: &Raw) -> Result<(Vec<Raw>, Vec<Raw>), String> {
    if starts(raw, b'{') {
        let mut fields = fields(raw)?;
        let mut take = |names: &[&str]| -> Result<Raw, String> {
            let mut found = names.iter().filter_map(|k| fields.remove(*k));
            match (found.next(), found.next()) {
                (Some(value), None) => Ok(value),
                _ => Err(format!("expected one `{}` field", names[0])),
            }
        };
        let (x, y) = (take(&["inputs", "input", "x"])?, take(&["output", "y"])?);
        if let Some(key) = fields.keys().next() {
            return Err(format!("unknown field `{key}`"));
        }
        return Ok((side(&x)?, side(&y)?));
    }
    let mut row = items(raw).map_err(|_| "expected an input/output pair")?;
    let output = row.pop().ok_or("expected an input/output pair")?;
    let inputs = match row.as_slice() {
        [one] => side(one)?,
        _ => row,
    };
    Ok((inputs, side(&output)?))
}

fn big_name(name: &str) -> Option<Ty> {
    match name {
        "bool" => Some(Ty::Bool),
        "BigInt" => Some(Ty::BigInt),
        "BigUint" => Some(Ty::BigUint),
        _ => IntTy::from_name_02(name).map(Ty::Int),
    }
}

impl Table {
    pub fn read(path: &Path) -> Result<Self, String> {
        use makoto_base::{digest, DigestKind};
        let raw = read(path, "--examples")?;
        let fail = |e: String| format!("--examples: {e}");
        let mut table = Self {
            input_types: None,
            output_type: None,
            rows: Vec::new(),
            digest: digest(DigestKind::Source, raw.get().as_bytes()).to_string(),
        };
        let rows = if starts(&raw, b'{') {
            let mut fields = fields(&raw).map_err(fail)?;
            let types = |e: String| fail(format!("types must be names such as \"BigInt\": {e}"));
            if let Some(names) = fields.remove("input_types") {
                table.input_types = Some(parse(&names).map_err(types)?);
            }
            if let Some(name) = fields.remove("output_type") {
                table.output_type = Some(parse(&name).map_err(types)?);
            }
            let rows = fields.remove("examples");
            if let Some(key) = fields.keys().next() {
                return Err(fail(format!("unknown field `{key}`")));
            }
            rows.ok_or_else(|| fail("missing `examples`".into()))?
        } else {
            raw
        };
        let rows = items(&rows).map_err(|e| fail(format!("{e} of input/output pairs")))?;
        if !(1..=MAX_ROWS).contains(&rows.len()) {
            return Err(fail(format!("expected 1..={MAX_ROWS} examples")));
        }
        table.rows = rows
            .iter()
            .enumerate()
            .map(|(i, row)| example(row).map_err(|e| fail(format!("row {i}: {e}"))))
            .collect::<Result<_, _>>()?;
        Ok(table)
    }

    /// Whether the original 32-bit fitter cannot represent this table. Quoted
    /// integers ask for exact handling even when they are small.
    pub fn needs_exact(&self) -> bool {
        let declared = self.input_types.iter().flatten().chain(&self.output_type);
        if declared
            .into_iter()
            .any(|t| big_name(t).is_some_and(|t| wide(&t)))
        {
            return true;
        }
        self.rows
            .iter()
            .flat_map(|(x, y)| x.iter().chain(y))
            .any(|raw| match cell(raw) {
                Ok(Cell::Int { value, quoted }) => {
                    quoted || i32::try_from(&value).is_err() && u32::try_from(&value).is_err()
                }
                _ => false,
            })
    }

    pub fn decode(&self) -> Result<Examples, String> {
        let fail = |e: String| format!("--examples: {e}");
        let (width, count) = (self.rows[0].0.len(), self.rows[0].1.len());
        if !(1..=16).contains(&width) || !(1..=8).contains(&count) {
            return Err(fail(
                "expected 1..=16 input and 1..=8 output coordinates".into(),
            ));
        }
        if self.input_types.as_ref().is_some_and(|t| t.len() != width) {
            return Err(fail(format!("expected {width} entries in input_types")));
        }
        let mut columns = vec![Column::default(); width];
        let mut result = Column::default();
        let (mut rows, mut labels) = (Vec::new(), Vec::new());
        for (i, (x, y)) in self.rows.iter().enumerate() {
            if x.len() != width || y.len() != count {
                return Err(fail(format!(
                    "row {i} needs {width} inputs and {count} outputs"
                )));
            }
            let row = columns
                .iter_mut()
                .zip(x)
                .enumerate()
                .map(|(j, (c, raw))| {
                    c.observe(raw)
                        .map_err(|e| fail(format!("row {i}, input {j}: {e}")))
                })
                .collect::<Result<Vec<_>, _>>()?;
            let label = y
                .iter()
                .enumerate()
                .map(|(j, raw)| {
                    result
                        .observe(raw)
                        .map_err(|e| fail(format!("row {i}, output {j}: {e}")))
                })
                .collect::<Result<Vec<_>, _>>()?;
            rows.push(row);
            labels.push(label);
        }
        let mut seen = BTreeMap::new();
        for (i, row) in rows.iter().enumerate() {
            if let Some(first) = seen.insert(row, i) {
                let reason = if labels[first] == labels[i] {
                    "duplicate input"
                } else {
                    "conflicting outputs for the same input"
                };
                return Err(fail(format!("rows {first} and {i}: {reason}")));
            }
        }
        let inputs = columns
            .iter()
            .enumerate()
            .map(|(j, c)| {
                c.ty(self.input_types.as_ref().map(|t| t[j].as_str()))
                    .map_err(|e| fail(format!("input {j}: {e}")))
            })
            .collect::<Result<_, _>>()?;
        let output = result
            .ty(self.output_type.as_deref())
            .map_err(|e| fail(format!("output: {e}")))?;
        Ok(Examples {
            inputs,
            output,
            rows,
            labels,
        })
    }

    /// Reject declarations that contradict an existing target.
    pub fn check_types(
        &self,
        data: &Examples,
        inputs: &[Ty],
        outputs: &[Ty],
    ) -> Result<(), String> {
        let (width, count) = (data.inputs.len(), data.labels[0].len());
        if (width, count) != (inputs.len(), outputs.len()) {
            return Err(format!(
                "--examples has {width} inputs and {count} outputs, but the target has {} and {}",
                inputs.len(),
                outputs.len()
            ));
        }
        let declared = self.input_types.is_some();
        for (i, (have, want)) in data.inputs.iter().zip(inputs).enumerate() {
            if (declared && have != want) || (*have == Ty::Bool) != (*want == Ty::Bool) {
                return Err(format!("--examples input {i} does not match target type"));
            }
        }
        for (i, want) in outputs.iter().enumerate() {
            if (self.output_type.is_some() && data.output != *want)
                || (data.output == Ty::Bool) != (*want == Ty::Bool)
            {
                return Err(format!("--examples output {i} does not match target type"));
            }
        }
        for (i, (x, y)) in data.rows.iter().zip(&data.labels).enumerate() {
            let fits = |types: &[Ty], row: &[BigInt]| {
                types.iter().zip(row).all(|(t, n)| range(t).contains(n))
            };
            if !fits(inputs, x) || !fits(outputs, y) {
                return Err(format!("--examples row {i} does not fit the target types"));
            }
        }
        Ok(())
    }
}

#[derive(Clone, Default)]
struct Column {
    boolean: Option<bool>,
    // Zero belongs to every integer type, so it never excludes one here.
    low: BigInt,
    high: BigInt,
}

impl Column {
    fn observe(&mut self, raw: &Raw) -> Result<BigInt, String> {
        let cell = cell(raw)?;
        let boolean = matches!(cell, Cell::Bool(_));
        if self.boolean.replace(boolean).is_some_and(|b| b != boolean) {
            return Err("cannot mix booleans and integers".into());
        }
        Ok(match cell {
            Cell::Bool(b) => u8::from(b).into(),
            Cell::Int { value, .. } => {
                if value < self.low {
                    self.low.clone_from(&value);
                }
                if value > self.high {
                    self.high.clone_from(&value);
                }
                value
            }
        })
    }

    /// An undeclared column has unknown future values. Give it the widest
    /// type instead of guessing a width or a sign from the observed ones.
    fn ty(&self, declared: Option<&str>) -> Result<Ty, String> {
        let boolean = self.boolean == Some(true);
        let Some(name) = declared else {
            return Ok(match boolean {
                true => Ty::Bool,
                false => Ty::BigInt,
            });
        };
        let ty = big_name(name).ok_or_else(|| format!("unsupported type {name}"))?;
        if boolean != (ty == Ty::Bool) {
            return Err(format!("the observed values do not have type {name}"));
        }
        let r = range(&ty);
        if !boolean && !(r.contains(&self.low) && r.contains(&self.high)) {
            return Err(format!("integer values do not fit {name}"));
        }
        Ok(ty)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn raw(text: &str) -> Raw {
        Raw::new(text).unwrap()
    }

    /// Rebuild the parser's own value from the split text.
    fn rebuilt(raw: &Raw) -> serde_json::Value {
        match raw.get().as_bytes()[0] {
            b'[' => items(raw).unwrap().iter().map(rebuilt).collect(),
            b'{' => {
                let all = fields(raw).unwrap();
                all.iter().map(|(k, v)| (k.clone(), rebuilt(v))).collect()
            }
            _ => parse(raw).unwrap(),
        }
    }

    #[test]
    fn split_text_agrees_with_the_parser() {
        for text in [
            "[]",
            " { } ",
            "[ [ ] , { } , [[1], 2] ]",
            r#"{"a,b": [1, "],:"], "c\\": {"d\"}": null, "\u0065": "\\\""}, "é:": "}"}"#,
            "\t[true,\r\n false , -7, \"x\"]\n",
        ] {
            let expected: serde_json::Value = serde_json::from_str(text).unwrap();
            assert_eq!(rebuilt(&raw(text)), expected, "{text}");
        }
        for bad in [
            "", "[1,]", "[1 2]", "{\"a\"}", "[1]]", "[1", "01", "\"\\x\"",
        ] {
            assert!(Raw::new(bad).is_err(), "{bad}");
        }
        assert!(fields(&raw(r#"{"a": 1, "\u0061": 2}"#)).is_err());
    }

    /// Certificates are read with the same parser. The `raw_value` and
    /// `arbitrary_precision` features would give these keys a second meaning.
    #[test]
    fn the_shared_parser_has_no_reserved_keys() {
        for key in [
            "$serde_json::private::RawValue",
            "$serde_json::private::Number",
        ] {
            let text = format!("{{\"{key}\":\"1\"}}");
            let value: serde_json::Value = serde_json::from_str(&text).unwrap();
            assert_eq!(value[key], "1");
        }
    }

    #[test]
    fn numbers_keep_every_digit() {
        let n: BigInt = BigInt::from(2).pow(4096) + 1;
        for (text, quoted) in [(n.to_string(), false), (format!("\"{n}\""), true)] {
            assert_eq!(
                cell(&raw(&text)),
                Ok(Cell::Int {
                    value: n.clone(),
                    quoted
                })
            );
        }
        let negative = cell(&raw(&format!("-{n}"))).unwrap();
        assert_eq!(
            negative,
            Cell::Int {
                value: -n,
                quoted: false
            }
        );
        for bad in [
            "1.0", "1e3", "\"1e3\"", "\"0x10\"", "\"\"", "\"1_0\"", "null", "{}", "[]",
        ] {
            assert!(cell(&raw(bad)).is_err(), "{bad}");
        }
        assert!(cell(&raw(&"9".repeat(MAX_DIGITS + 1))).is_err());
    }

    #[test]
    fn bounds_accept_open_sides_and_reject_empty_intervals() {
        let types = [Ty::BigUint, Ty::Int(IntTy::I8)];
        let b = bounds(r#"[["5", null], [null, 7]]"#, &types).unwrap();
        assert_eq!((b[0].min.clone(), b[0].max.clone()), (Some(5.into()), None));
        assert_eq!(
            (b[1].min.clone(), b[1].max.clone()),
            (Some((-128).into()), Some(7.into()))
        );
        for bad in [
            "[]",
            "[[1,2]]",
            "[[1,2],[3]]",
            "[[2,1],[0,0]]",
            "[[-1,2],[0,0]]",
            "[[0,1],[0,1.5]]",
            "5",
        ] {
            assert!(bounds(bad, &types).is_err(), "{bad}");
        }
    }

    #[test]
    fn objects_reject_repeated_and_unknown_fields() {
        for good in [
            r#"{"x": [1, 2], "y": 3}"#,
            r#"{"inputs": [1, 2], "output": 3}"#,
            "[1, 2, 3]",
            "[[1, 2], 3]",
        ] {
            let (x, y) = example(&raw(good)).unwrap();
            assert_eq!((x.len(), y.len()), (2, 1), "{good}");
        }
        for bad in [
            r#"{"x": 1, "x": 2, "y": 3}"#,
            r#"{"x": 1, "input": 2, "y": 3}"#,
            r#"{"x": 1, "y": 3, "z": 4}"#,
            r#"{"x": 1}"#,
            "[]",
            "7",
        ] {
            assert!(example(&raw(bad)).is_err(), "{bad}");
        }
    }
}
