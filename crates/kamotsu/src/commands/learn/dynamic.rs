//! Pair a fixed feature vector with the original variable-sized arguments.
use super::{options::Sampling, recursive};
use makoto_core::{FnId, IntTy, ParamMode, Program, Ty};
use makoto_interp::Value;
use makoto_learn::Bounds;
use serde_json::Value as Json;
use std::io::Read;
use std::path::Path;

mod graph;
mod sequence;

// Parameter names, fresh prefix, used columns -> statements and expressions.
pub(super) type Emitter = Box<dyn Fn(&[&str], &str, &[bool], bool) -> (String, Vec<String>)>;
pub(super) struct Encoding {
    pub input_digest: String,
    pub arguments: Vec<Vec<Value>>,
    pub rows: Vec<Vec<i64>>,
    pub bounds: Vec<Bounds>,
    pub names: Vec<String>,
    pub emitter: Emitter,
}

// Different graphs or sequences can have identical reductions. Identify the
// original observations separately from the matrix used to train the model.
pub(super) fn input_digest(items: &[Json]) -> String {
    use makoto_base::{digest, DigestKind};
    digest(
        DigestKind::Source,
        &serde_json::to_vec(items).expect("JSON input"),
    )
    .to_string()
}

pub(super) const MAX_LEN: usize = 4096;
const MAX_ROWS: usize = 4096;
pub(super) const MAX_VALUES: usize = 262144;
const LENGTH: Bounds = Bounds {
    min: 0,
    max: MAX_LEN as i64,
};

pub(super) fn read_json(path: &Path) -> Result<Json, String> {
    const LIMIT: u64 = 16 << 20;
    let mut bytes = vec![];
    std::fs::File::open(path)
        .and_then(|f| f.take(LIMIT + 1).read_to_end(&mut bytes))
        .map_err(|e| format!("cannot read {}: {e}", path.display()))?;
    if bytes.len() as u64 > LIMIT {
        return Err("--inputs exceeds 16 MiB".into());
    }
    let json: Json =
        serde_json::from_slice(&bytes).map_err(|e| format!("invalid --inputs JSON: {e}"))?;
    if !json
        .as_array()
        .is_some_and(|a| (2..=MAX_ROWS).contains(&a.len()))
    {
        return Err(format!("expected 2..={MAX_ROWS} dynamic input rows"));
    }
    Ok(json)
}

pub(super) fn load(
    p: &Program,
    id: FnId,
    sampling: &Sampling,
) -> Result<Option<(&'static str, Encoding)>, String> {
    // Preserve the established pool distances for minimization.
    load_with_folds(p, id, sampling, false)
}

pub(super) fn load_with_folds(
    p: &Program,
    id: FnId,
    sampling: &Sampling,
    with_folds: bool,
) -> Result<Option<(&'static str, Encoding)>, String> {
    let f = p.func(id);
    let params: Vec<_> = f
        .params
        .iter()
        .map(|a| (a.mode, &f.locals[a.local.index()].ty))
        .collect();
    let teacher = f.name.name.clone();
    let (kind, data) = match params.as_slice() {
        [(ParamMode::Ref, Ty::Slice(t))] | [(ParamMode::Ref, Ty::Vec(t))] => {
            let vector = matches!(params[0].1, Ty::Vec(_));
            (
                "sequence",
                sequence::load(sampling, Scalar::new(t)?, vector, teacher, with_folds)?,
            )
        }
        [(ParamMode::Ref, Ty::Slice(nodes)), (ParamMode::Ref, Ty::Slice(from)), (ParamMode::Ref, Ty::Slice(to)), (ParamMode::Value, Ty::Int(IntTy::U32))]
            if **from == Ty::Int(IntTy::U32) && **to == Ty::Int(IntTy::U32) =>
        {
            (
                "graph",
                graph::load(sampling, Scalar::new(nodes)?, teacher)?,
            )
        }
        _ if recursive::accepts(p, id) => {
            let Sampling::Provided(path) = sampling else {
                return Err("recursive records require --inputs FILE".into());
            };
            ("recursive", recursive::load(p, id, path)?)
        }
        _ => return Ok(None),
    };
    if data.arguments.len() != data.rows.len()
        || !(2..=MAX_ROWS).contains(&data.rows.len())
        || data.bounds.len() != data.names.len()
        || !(1..=16).contains(&data.bounds.len())
    {
        return Err("invalid dynamic feature dimensions".into());
    }
    Ok(Some((kind, data)))
}

#[derive(Clone, Copy)]
enum Scalar {
    Bool,
    Int(IntTy),
}
impl Scalar {
    fn new(t: &Ty) -> Result<Self, String> {
        match t {
            Ty::Bool => Ok(Self::Bool),
            Ty::Int(i) if i.bits() <= 32 => Ok(Self::Int(*i)),
            _ => Err("elements must be boolean or 8/16/32-bit integers".into()),
        }
    }
    fn bounds(self) -> Bounds {
        match self {
            Self::Bool => Bounds { min: 0, max: 1 },
            Self::Int(i) => Bounds {
                min: i.min() as i64,
                max: i.max() as i64,
            },
        }
    }
    fn sum(self) -> Option<Bounds> {
        let b = self.bounds();
        let lo = b.min * MAX_LEN as i64;
        let hi = b.max * MAX_LEN as i64;
        // Accumulate in i32 for the native reduction, then widen once for
        // the model. This excludes 32-bit payloads at the current length cap.
        (lo >= i32::MIN as i64 && hi <= i32::MAX as i64).then_some(Bounds { min: lo, max: hi })
    }
    fn value(self, x: i64) -> Value {
        match self {
            Self::Bool => Value::Bool(x != 0),
            Self::Int(i) => Value::int(x.into(), i),
        }
    }
    fn expression(self, x: &str) -> String {
        match self {
            Self::Bool => format!("(if {x} {{ 1i64 }} else {{ 0i64 }})"),
            Self::Int(_) => format!("({x} as i64)"),
        }
    }
    fn parse(self, x: &Json) -> Result<i64, String> {
        let b = self.bounds();
        let n = match self {
            Self::Bool => x.as_bool().map(i64::from).or_else(|| x.as_i64()),
            _ => x.as_i64(),
        };
        n.filter(|v| (b.min..=b.max).contains(v))
            .ok_or_else(|| format!("expected an element in {}..={}", b.min, b.max))
    }
}

pub(super) struct Generator(u64);
impl Generator {
    pub(super) fn index(&mut self, n: u64) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0 % n
    }
    fn scalar(&mut self, t: Scalar) -> i64 {
        let b = t.bounds();
        b.min + self.index((b.max - b.min + 1) as u64) as i64
    }
}
pub(super) fn examples(
    sampling: &Sampling,
    generate: impl Fn(usize, &mut Generator) -> Json,
) -> Result<Vec<Json>, String> {
    let mut rng = Generator(0x6d616b6f746f);
    match sampling {
        Sampling::Provided(path) => {
            let Json::Array(rows) = read_json(path)? else {
                unreachable!()
            };
            Ok(rows)
        }
        Sampling::Generated(n) if *n <= MAX_ROWS => {
            Ok((0..*n).map(|i| generate(i, &mut rng)).collect())
        }
        _ => Err(format!(
            "variable inputs require --inputs FILE or --samples N (2..={MAX_ROWS})"
        )),
    }
}

fn values(t: Scalar, row: &Json, remaining: &mut usize) -> Result<Vec<i64>, String> {
    let items = row.as_array().ok_or("expected an array of scalar values")?;
    if items.len() > MAX_LEN || items.len() > *remaining {
        return Err(format!(
            "maximum length {MAX_LEN}, maximum of {MAX_VALUES} elements across all rows"
        ));
    }
    *remaining -= items.len();
    items.iter().map(|v| t.parse(v)).collect()
}

#[cfg(test)]
mod tests;
