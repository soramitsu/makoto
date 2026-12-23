//! Keep arbitrary-precision coordinates in their original signed units. A
//! missing endpoint really is open, including in the machine-readable report.
use super::{json, BigInt, Json, Minimize, SearchShape, Ty};

pub(super) type Bound = (Option<BigInt>, Option<BigInt>);

pub(super) fn range(ty: &Ty) -> Bound {
    match ty {
        Ty::Bool => (Some(0.into()), Some(1.into())),
        Ty::Int(t) => (Some(t.min_big()), Some(t.max_big())),
        Ty::BigUint => (Some(0.into()), None),
        Ty::BigInt => (None, None),
        _ => unreachable!("checked integer coordinate"),
    }
}

pub(super) fn within((min, max): &Bound, n: &BigInt) -> bool {
    min.as_ref().is_none_or(|x| x <= n) && max.as_ref().is_none_or(|x| n <= x)
}

pub(super) fn contains(ty: &Ty, n: &BigInt) -> bool {
    within(&range(ty), n)
}

fn coordinate(i: usize, ty: &Ty, value: &Json) -> Result<BigInt, String> {
    let name = match ty {
        Ty::Bool => "bool",
        Ty::Int(t) => t.name(),
        Ty::BigInt => "BigInt",
        Ty::BigUint => "BigUint",
        _ => unreachable!("checked numeric coordinate"),
    };
    let x = match value {
        Json::Bool(b) if *ty == Ty::Bool => Some(BigInt::from(u8::from(*b))),
        Json::Number(n) => n.as_i128().map(BigInt::from),
        Json::String(s) => super::super::options::decimal(s),
        _ => None,
    }
    .ok_or_else(|| {
        format!(
            "coordinate {} needs an exact {name} value, use decimal strings for large integers",
            i + 1
        )
    })?;
    if !contains(ty, &x) {
        return Err(format!(
            "coordinate {} is outside the range of {name}",
            i + 1
        ));
    }
    Ok(x)
}

pub(super) fn row(shape: &SearchShape, row: &[Json]) -> Result<Vec<BigInt>, String> {
    if row.len() != shape.axes.len() {
        return Err(format!(
            "expected {} input coordinates, got {}",
            shape.axes.len(),
            row.len()
        ));
    }
    shape
        .axes
        .iter()
        .zip(row)
        .enumerate()
        .map(|(i, (ty, v))| coordinate(i, ty, v))
        .collect()
}

pub(super) fn ranges(shape: &SearchShape) -> Vec<Bound> {
    shape.axes.iter().map(range).collect()
}

pub(super) fn bounds(shape: &SearchShape, options: &Minimize) -> Result<Vec<Bound>, String> {
    let Some(bounds) = &options.bounds else {
        return Ok(ranges(shape));
    };
    if bounds.len() != shape.axes.len() {
        return Err(format!("expected {} pairs in --bounds", shape.axes.len()));
    }
    shape
        .axes
        .iter()
        .zip(bounds)
        .enumerate()
        .map(|(i, (ty, [lo, hi]))| {
            let (min, max) = range(ty);
            let endpoint = |v: &Json, default| {
                if v.is_null() {
                    Ok(default)
                } else {
                    coordinate(i, ty, v)
                        .map(Some)
                        .map_err(|e| format!("--bounds {e}"))
                }
            };
            let pair = (endpoint(lo, min)?, endpoint(hi, max)?);
            if matches!(&pair, (Some(a), Some(b)) if a > b) {
                return Err("--bounds minimum exceeds maximum".into());
            }
            Ok(pair)
        })
        .collect()
}

pub(super) fn strings(row: &[BigInt]) -> Vec<String> {
    row.iter().map(ToString::to_string).collect()
}

pub(super) fn describe(bounds: &[Bound]) -> Json {
    let (min, max): (Vec<_>, Vec<_>) = bounds
        .iter()
        .map(|(lo, hi)| {
            (
                lo.as_ref().map(ToString::to_string),
                hi.as_ref().map(ToString::to_string),
            )
        })
        .unzip();
    json!({"kind":"box", "min":min, "max":max})
}

pub(super) fn spans(bounds: &[Bound]) -> Vec<Option<String>> {
    bounds
        .iter()
        .map(|(lo, hi)| Some((hi.as_ref()? - lo.as_ref()?).to_string()))
        .collect()
}

pub(super) fn pool_spans(rows: &[Vec<BigInt>]) -> Vec<Option<String>> {
    (0..rows[0].len())
        .map(|j| {
            let values = rows.iter().map(|r| &r[j]);
            Some((values.clone().max()? - values.min()?).to_string())
        })
        .collect()
}
