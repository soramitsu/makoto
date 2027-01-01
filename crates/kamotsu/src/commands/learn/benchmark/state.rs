//! Produce native fixtures only after an all-input semantic comparison.
//! A row describes the entire input, including private fields in declaration
//! order. Both interpreted calls bind fresh storage to those same values.
use super::super::{equivalence, proof, shape::Shape};
use super::{StateCase, MAX_ROWS};
use makoto_core::{FnId, ParamMode, Program, Ty, TypeDef, TypeOrigin};
use makoto_interp::{Interpreter, Value};
use serde_json::Value as Json;
use std::path::Path;

// Bound expanded storage before constructing any arrays, including for
// zero-width elements and potentially large, rarely returned enum payloads.
fn charge(
    p: &Program,
    ty: &Ty,
    output: bool,
    copies: usize,
    depth: usize,
    remaining: &mut usize,
) -> Result<(), String> {
    const LIMIT: &str = "state benchmark exceeds the fixture storage or nesting limit";
    if depth > 32 {
        return Err(LIMIT.into());
    }
    *remaining = remaining.checked_sub(copies).ok_or(LIMIT)?;
    let mut child = |t: &Ty, n: usize| {
        charge(
            p,
            t,
            output,
            copies.checked_mul(n).ok_or(LIMIT)?,
            depth + 1,
            remaining,
        )
    };
    match ty {
        Ty::Unit | Ty::Bool => (),
        Ty::Int(t) if !t.is_wide() => (),
        Ty::Option(t) => child(t, 1)?,
        Ty::Array(t, n) => child(t, (*n as usize).max(1))?,
        Ty::Struct(id) => {
            let TypeDef::Struct(s) = p.ty(*id) else {
                return Err("expected record".into());
            };
            if !s.copy {
                return Err("state benchmarks require Copy records".into());
            }
            for field in &s.fields {
                child(&field.ty, 1)?;
            }
        }
        Ty::Enum(id) if output => {
            let TypeDef::Enum(e) = p.ty(*id) else {
                return Err("expected enum".into());
            };
            if e.origin == Some(TypeOrigin::FnType) {
                return Err("state benchmarks cannot return functions".into());
            }
            for t in e.payloads.iter().flatten() {
                child(t, 1)?;
            }
        }
        _ => return Err("unsupported state benchmark type".into()),
    }
    Ok(())
}

// An absent Option still occupies its payload coordinates, all zero. Requiring
// the placeholders keeps subsequent column numbers independent of the tag.
fn decode(
    p: &Program,
    ty: &Ty,
    row: &mut std::slice::Iter<'_, Json>,
    inactive: bool,
) -> Result<Value, String> {
    match ty {
        Ty::Unit => Ok(Value::Unit),
        Ty::Array(elem, n) => (0..*n)
            .map(|_| decode(p, elem, row, inactive))
            .collect::<Result<_, _>>()
            .map(Value::Array),
        Ty::Struct(id) => {
            let TypeDef::Struct(s) = p.ty(*id) else {
                return Err("expected record".into());
            };
            let fields = s
                .fields
                .iter()
                .map(|f| decode(p, &f.ty, row, inactive))
                .collect::<Result<_, _>>()?;
            Ok(Value::Struct(*id, fields))
        }
        Ty::Option(t) => {
            let present = decode(p, &Ty::Bool, row, inactive)? == Value::Bool(true);
            let payload = decode(p, t, row, !present)?;
            Ok(Value::Option(present.then(|| Box::new(payload))))
        }
        Ty::Int(_) | Ty::Bool => {
            let cell = row.next().ok_or("missing input coordinate")?;
            let value = match (ty, cell) {
                (Ty::Bool, Json::Bool(b)) => Some(i128::from(*b)),
                (Ty::Int(_), Json::String(s)) => s.parse::<i128>().ok(),
                (_, Json::Number(n)) => n.as_i128(),
                _ => None,
            }
            .ok_or("expected an exact integer or Boolean")?;
            if inactive && value != 0 {
                return Err("inactive Option payload must be zero".into());
            }
            match ty {
                Ty::Bool if matches!(value, 0 | 1) => Ok(Value::Bool(value == 1)),
                Ty::Int(t) if t.contains(value) => Ok(Value::int(value, *t)),
                _ => Err(format!("input coordinate outside {ty:?}")),
            }
        }
        _ => Err("unsupported state benchmark input".into()),
    }
}

pub(super) fn cases(
    p: &Program,
    teacher: FnId,
    target: FnId,
    path: &Path,
) -> Result<Vec<StateCase>, String> {
    Shape::matching_signature(p, teacher, target)?;
    let cases = observe(p, teacher, path)?;
    validate(p, target, &cases)?;
    Ok(cases)
}

fn transition(
    p: &Program,
    interp: &Interpreter<'_>,
    id: FnId,
    args: &[Value],
    row: usize,
) -> Result<(Value, Vec<Option<Value>>), String> {
    let f = p.func(id);
    let result = interp
        .run_function(id, args, &[], &mut std::io::sink())
        .map_err(|e| e.to_string())?;
    let value =
        equivalence::returned(&result).map_err(|e| format!("{} on row {row}: {e}", f.name))?;
    if result.referents.len() != f.params.len()
        || f.params
            .iter()
            .zip(&result.referents)
            .any(|(param, v)| (param.mode == ParamMode::RefMut) != v.is_some())
    {
        return Err(format!("incomplete final mutable state on row {row}"));
    }
    Ok((value.clone(), result.referents))
}

pub(super) fn validate(p: &Program, id: FnId, cases: &[StateCase]) -> Result<(), String> {
    let interp = Interpreter::new(p).map_err(|e| e.to_string())?;
    for (i, case) in cases.iter().enumerate() {
        let (actual, after) = transition(p, &interp, id, &case.args, i)?;
        if actual != case.expected || after != case.referents {
            return Err(format!("interpreter transitions differ on row {i}"));
        }
    }
    Ok(())
}

// Freeze the examples once. No candidate body or timing can change its labels.
pub(in crate::commands::learn) fn observe(
    p: &Program,
    teacher: FnId,
    path: &Path,
) -> Result<Vec<StateCase>, String> {
    let f = p.func(teacher);
    if !f.params.iter().any(|a| a.mode == ParamMode::RefMut) {
        return Err("state benchmark needs at least one mutable argument".into());
    }
    observe_inputs(p, teacher, &proof::read(path, 16 << 20)?)
}

// Refinement permits different answers. Interpret both implementations on
// the same frozen bytes, including independent fresh mutable storage.
pub(super) fn observe_inputs(
    p: &Program,
    teacher: FnId,
    inputs: &[u8],
) -> Result<Vec<StateCase>, String> {
    let f = p.func(teacher);
    let rows: Vec<Vec<Json>> = serde_json::from_slice(inputs)
        .map_err(|e| format!("--inputs expects an array of coordinate rows: {e}"))?;
    if !(1..=MAX_ROWS).contains(&rows.len()) {
        return Err(format!(
            "--inputs needs 1..={MAX_ROWS} state benchmark rows"
        ));
    }
    let mut remaining = 1 << 20;
    for param in &f.params {
        let copies = if param.mode == ParamMode::RefMut {
            2
        } else {
            1
        };
        charge(
            p,
            &f.locals[param.local.index()].ty,
            false,
            rows.len() * copies,
            0,
            &mut remaining,
        )?;
    }
    charge(p, &f.ret, true, rows.len(), 0, &mut remaining)?;

    let interp = Interpreter::new(p).map_err(|e| e.to_string())?;
    let mut cases = Vec::with_capacity(rows.len());
    for (i, row) in rows.iter().enumerate() {
        let mut cells = row.iter();
        let mut args = Vec::new();
        for param in &f.params {
            args.push(
                decode(p, &f.locals[param.local.index()].ty, &mut cells, false)
                    .map_err(|e| format!("--inputs row {i}: {e}"))?,
            );
        }
        if cells.len() != 0 {
            return Err(format!("--inputs row {i} has extra coordinates"));
        }
        let (expected, referents) = transition(p, &interp, teacher, &args, i)?;
        cases.push(StateCase {
            args,
            expected,
            referents,
        });
    }
    Ok(cases)
}
