//! Interpret the same pure stop function that the generated decoder calls.
//! The final parameter is a machine-sized position, even for byte decoders.
use super::{clean_run, FnId, HiddenWidth, IntTy, Interpreter, Outcome, Program, Ty, Value};
use makoto_core::{pure_call_closure, ParamMode, QName};
use makoto_learn::hidden_graph::MAX_WIDTH;

pub(super) fn validate(
    p: &Program,
    target: FnId,
    name: &QName,
    channels: usize,
    hidden: HiddenWidth,
) -> Result<(FnId, usize), String> {
    if name.module != p.func(target).name.module {
        return Err("--stop-predicate must be in the target module".into());
    }
    let index = p
        .fns
        .iter()
        .position(|f| f.name == *name)
        .ok_or_else(|| format!("unknown stop predicate {name}"))?;
    let id = FnId(index as u32);
    let f = p.func(id);
    let width = f.params.len().saturating_sub(channels + 1);
    if !(1..=MAX_WIDTH).contains(&width)
        || f.ret != Ty::Bool
        || !f.params.iter().enumerate().all(|(i, a)| {
            let ty = if i == channels + width {
                IntTy::Usize
            } else {
                IntTy::U8
            };
            let local = &f.locals[a.local.index()];
            a.mode == ParamMode::Value && !local.ghost && local.ty == Ty::Int(ty)
        })
    {
        return Err(format!("stop predicate {name} must take {channels} row byte(s), 1..={MAX_WIDTH} context bytes and a usize position, returning bool"));
    }
    if matches!(hidden,HiddenWidth::Fixed(w) if w!=width) {
        return Err(format!(
            "stop predicate {name} requires --hidden-width {width}"
        ));
    }
    if !f.requires.is_empty() || !pure_call_closure(p, id) {
        return Err(format!(
            "stop predicate {name} must be a pure total function without preconditions"
        ));
    }
    Ok((id, width))
}

type Test<'a> = dyn FnMut(&[u8], &[u8], usize) -> Option<bool> + 'a;

pub(super) fn fit<T: Send>(
    p: &Program,
    id: FnId,
    search: impl FnOnce(&mut Test<'_>) -> Result<T, String> + Send,
) -> Result<T, String> {
    let interpreter = Interpreter::new(p).map_err(|e| e.to_string())?;
    // Reuse the interpreter stack and argument buffer across positions and
    // candidates. A failed evaluation invalidates the current candidate.
    interpreter
        .with_function_runner(id, |run| {
            let mut args = Vec::with_capacity(p.func(id).params.len());
            search(&mut |row, context, k| {
                args.clear();
                args.extend(
                    row.iter()
                        .chain(context)
                        .map(|&v| Value::int(i128::from(v), IntTy::U8)),
                );
                args.push(Value::int(k as i128, IntTy::Usize));
                let result = run(&args).ok()?;
                match result.outcome {
                    Outcome::Returned(Value::Bool(value)) if clean_run(&result) => Some(value),
                    _ => None,
                }
            })
        })
        .map_err(|e| e.to_string())?
}
