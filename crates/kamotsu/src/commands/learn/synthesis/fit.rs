//! Fit straight-line transitions from examples alone. This pass sees the
//! signature and observations, never the teacher's statements. Observational
//! agreement is only a proposal for the independent all-input checker.
use super::super::benchmark::StateCase;
use makoto_core::{FnId, ParamMode, Program, Ty, TypeDef};
use makoto_interp::Value;
use makoto_learn::bit_tree::{self, Tree};
use makoto_syntax::ast::Param;
use std::fmt::Write;

struct Column {
    path: String,
    ty: Ty,
    before: Vec<i128>,
    after: Option<Vec<i128>>,
}

fn scalar(ty: &Ty, value: &Value) -> Option<i128> {
    match (ty, value) {
        (Ty::Bool, Value::Bool(b)) => Some(i128::from(*b)),
        (Ty::Int(t), Value::Int(x, actual)) if t == actual && !t.is_wide() && t.contains(*x) => {
            Some(*x)
        }
        _ => None,
    }
}

// Walk the same field on all rows. Unsupported fields disqualify the
// entire transition, even if that field was unchanged on every example.
fn columns<'a>(
    p: &Program,
    ty: &Ty,
    path: String,
    before: &[&'a Value],
    after: Option<&[&'a Value]>,
    out: &mut Vec<Column>,
) -> Option<()> {
    if out.len() >= 16 {
        return None;
    }
    if matches!(ty, Ty::Int(_) | Ty::Bool) {
        let read = |rows: &[&Value]| {
            rows.iter()
                .map(|v| scalar(ty, v))
                .collect::<Option<Vec<_>>>()
        };
        out.push(Column {
            path,
            ty: ty.clone(),
            before: read(before)?,
            after: match after {
                Some(rows) => Some(read(rows)?),
                None => None,
            },
        });
        return Some(());
    }
    let mut child = |i: usize, path: String, field: &Ty| {
        let project = |rows: &[&'a Value]| {
            rows.iter()
                .map(|&v| match (ty, v) {
                    (Ty::Struct(id), Value::Struct(actual, xs)) if actual == id => xs.get(i),
                    (Ty::Array(_, _), Value::Array(xs)) => xs.get(i),
                    _ => None,
                })
                .collect::<Option<Vec<_>>>()
        };
        let post = match after {
            Some(rows) => Some(project(rows)?),
            None => None,
        };
        columns(p, field, path, &project(before)?, post.as_deref(), out)
    };
    match ty {
        Ty::Struct(id) => {
            let TypeDef::Struct(s) = p.ty(*id) else {
                return None;
            };
            if !s.copy || s.origin.is_some() || s.fields.is_empty() {
                return None;
            }
            for (i, field) in s.fields.iter().enumerate() {
                child(i, format!("{path}.{}", field.name), &field.ty)?;
            }
        }
        Ty::Array(elem, n) if *n != 0 => {
            for i in 0..*n as usize {
                child(i, format!("{path}[{i}]"), elem)?;
            }
        }
        _ => return None,
    }
    Some(())
}

fn boolean(inputs: &[&Column], y: &[i128]) -> Option<String> {
    fn emit(tree: &Tree, inputs: &[&Column], depth: usize) -> Option<String> {
        match tree {
            Tree::Leaf(bit) => Some(bit.to_string()),
            Tree::Split { test, low, high } if depth < 3 => {
                let guard = &inputs[test.column].path;
                let yes = emit(high, inputs, depth + 1)?;
                let no = emit(low, inputs, depth + 1)?;
                Some(match (yes.as_str(), no.as_str()) {
                    ("true", "false") => guard.clone(),
                    ("false", "true") => format!("!{guard}"),
                    _ => format!("if {guard} {{ {yes} }} else {{ {no} }}"),
                })
            }
            _ => None,
        }
    }
    let rows: Vec<Vec<u64>> = (0..y.len())
        .map(|i| inputs.iter().map(|c| c.before[i] as u64).collect())
        .collect();
    let labels: Vec<u64> = y.iter().map(|&b| b as u64).collect();
    let forest = bit_tree::fit(&rows, &vec![1; inputs.len()], &labels, 1).ok()?;
    emit(forest.trees.first()?, inputs, 0)
}

fn expression(inputs: &[Column], ty: &Ty, y: &[i128]) -> Option<String> {
    let xs: Vec<_> = inputs.iter().filter(|c| c.ty == *ty).collect();
    if let Some(x) = xs.iter().find(|x| x.before == y) {
        return Some(x.path.clone());
    }
    if y.iter().all(|&v| v == y[0]) {
        return match ty {
            Ty::Bool => Some((y[0] != 0).to_string()),
            Ty::Int(t) => Some(format!("{}{t}", y[0])),
            _ => None,
        };
    }
    let Ty::Int(t) = *ty else {
        return boolean(&xs, y);
    };
    for x in &xs {
        let delta = t.wrap(y[0] - x.before[0]);
        if x.before
            .iter()
            .zip(y)
            .all(|(&a, &b)| t.wrap(a + delta) == b)
        {
            return Some(format!("{} +% ({delta}{t})", x.path));
        }
        let mask = y[0] ^ x.before[0];
        if x.before.iter().zip(y).all(|(&a, &b)| a ^ mask == b) {
            return Some(format!("{} ^ ({mask}{t})", x.path));
        }
    }
    for a in &xs {
        for b in &xs {
            for op in ["^", "+%", "-%"] {
                if a.before.iter().zip(&b.before).zip(y).all(|((&l, &r), &v)| {
                    v == match op {
                        "^" => l ^ r,
                        "+%" => t.wrap(l + r),
                        _ => t.wrap(l - r),
                    }
                }) {
                    return Some(format!("{} {op} {}", a.path, b.path));
                }
            }
        }
    }
    None
}

pub(super) fn propose(
    p: &Program,
    target: FnId,
    cases: &[StateCase],
    params: &[Param],
) -> Option<String> {
    let f = p.func(target);
    if cases.is_empty()
        || !matches!(f.ret, Ty::Unit | Ty::Bool | Ty::Int(_))
        || params.len() != f.params.len()
        || !f.params.iter().any(|a| a.mode == ParamMode::RefMut)
    {
        return None;
    }
    let mut inputs = vec![];
    for (i, (param, arg)) in params.iter().zip(&f.params).enumerate() {
        let before = cases
            .iter()
            .map(|row| row.args.get(i))
            .collect::<Option<Vec<_>>>()?;
        let after = match arg.mode {
            ParamMode::RefMut => Some(
                cases
                    .iter()
                    .map(|row| row.referents.get(i)?.as_ref())
                    .collect::<Option<Vec<_>>>()?,
            ),
            ParamMode::Ref | ParamMode::Value => None,
            ParamMode::Ghost => return None,
        };
        columns(
            p,
            &f.locals[arg.local.index()].ty,
            param.name.name.clone(),
            &before,
            after.as_deref(),
            &mut inputs,
        )?;
    }

    // Bind every right-hand side (including the return value) before
    // writing any field. This also handles exchanging two mutable inputs.
    let mut prefix = String::from("next");
    while params.iter().any(|p| p.name.name.starts_with(&prefix)) {
        prefix.push('_');
    }
    let mut body = String::from("{\n");
    let mut writes = String::new();
    for (i, c) in inputs.iter().enumerate() {
        if let Some(y) = c.after.as_ref().filter(|y| *y != &c.before) {
            let rhs = expression(&inputs, &c.ty, y)?;
            writeln!(body, "    let {prefix}{i} = {rhs};").ok()?;
            writeln!(writes, "    {} = {prefix}{i};", c.path).ok()?;
        }
    }
    if f.ret != Ty::Unit {
        let y = cases
            .iter()
            .map(|row| scalar(&f.ret, &row.expected))
            .collect::<Option<Vec<_>>>()?;
        let rhs = expression(&inputs, &f.ret, &y)?;
        writeln!(body, "    let {prefix}_answer = {rhs};").ok()?;
        writeln!(writes, "    {prefix}_answer").ok()?;
    }
    body.push_str(&writes);
    body.push('}');
    Some(body)
}
