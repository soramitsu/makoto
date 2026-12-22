//! Lower a learned pre-emission guard. A caller's step budget can be
//! arbitrarily large, so never use it as an allocation size.
use super::{advance, clipped, function, predicate, Decoder, Rows};
use makoto_learn::sequence::predicate::Predicate;
use makoto_learn::sequence::stop::{Op, Operand, Stop, DEFAULT_LIMIT};
use serde_json::{json, Value};
use std::fmt::Write;

fn symbol(op: Op) -> &'static str {
    match op {
        Op::Le => "<=",
        Op::Ge => ">=",
    }
}

pub(super) fn record(rule: Stop, limit: Option<&str>) -> Value {
    let rhs = match rule.rhs {
        Operand::Constant(v) => json!({"constant":v}),
        Operand::Channel(i) => json!({"channel":i}),
        Operand::Context(i) => json!({"context":i}),
    };
    let limit = limit.map_or_else(|| json!(DEFAULT_LIMIT), |_| json!("steps"));
    json!({"channel":rule.channel,"op":symbol(rule.op),"rhs":rhs,"before_emit":true,"limit":limit})
}

fn operands(rule: Stop, row: &[String], context: &[String]) -> (String, String) {
    let rhs = match rule.rhs {
        Operand::Constant(v) => format!("{v}u8"),
        Operand::Channel(i) => row[i].clone(),
        Operand::Context(i) => context[i].clone(),
    };
    (row[rule.channel].clone(), rhs)
}

#[derive(Clone, Copy)]
pub(super) enum Guard<'a> {
    Simple(Stop),
    Decision(&'a Predicate),
    Function(&'a str),
    Learned(&'a super::Function),
}

pub(super) fn emit(
    code: &mut String,
    p: &str,
    rows: Rows,
    context: &[String],
    decoder: &Decoder,
    (guard, arg): (Guard<'_>, Option<&str>),
    optimize: bool,
) {
    let limit = format!("{p}limit");
    let budget = arg.map_or_else(|| format!("{DEFAULT_LIMIT}usize"), str::to_owned);
    writeln!(code, "let {limit} = {budget};").unwrap();
    let initial = decoder
        .initial
        .iter()
        .enumerate()
        .map(|(c, h)| {
            clipped(
                code,
                &format!("{p}seed{c}"),
                &[(&h.weights, context)],
                h.bias,
                true,
            )
        })
        .collect::<Vec<_>>();

    if let Guard::Function(name) = guard {
        if optimize && decoder.indexable() {
            scan(code, p, rows, context, decoder, name, &initial);
            // A long capped prefix with no stop falls back to incremental
            // emission. The repeated calls are pure and contract checked.
            emit(
                code,
                &format!("{p}slow"),
                rows,
                context,
                decoder,
                (guard, arg),
                false,
            );
            writeln!(code, "}}").unwrap();
            return;
        }
    }
    if let Guard::Learned(tree) = guard {
        if let Some(plan) = function::plan(tree, decoder).filter(|_| optimize) {
            let count = function::count(code, p, &initial, context, &limit, plan);
            super::emit(code, p, rows, context, decoder, Some(&count), true);
            return;
        }
    }
    if let Guard::Decision(tree) = guard {
        if let Some(plan) = predicate::plan(tree, decoder).filter(|_| optimize) {
            let count = predicate::count(code, p, &initial, &limit, &plan);
            super::emit(code, p, rows, context, decoder, Some(&count), true);
            return;
        }
    }
    if let Guard::Simple(rule) = guard {
        if let Some(stride) = rule.stride(decoder).filter(|_| optimize) {
            // The operands approach one another by one or two units per step.
            // Neither can saturate before they cross. Round the gap up in usize.
            let (a, b) = operands(rule, &initial, context);
            let (high, low) = if rule.op == Op::Le { (a, b) } else { (b, a) };
            let empty = rows.success("vec_new()");
            writeln!(
                code,
                "if {high} <= {low} {{return {empty};}}
            let {p}gap = ({high} - {low}) as usize;"
            )
            .unwrap();
            let until = if stride == 1 {
                format!("{p}gap")
            } else {
                format!("(({p}gap + 1) / 2)")
            };
            let take = format!("{p}take");
            writeln!(
                code,
                "let {p}until = {until};
            let {take} = if {p}until > {limit} {{ {limit} }} else {{ {p}until }};"
            )
            .unwrap();
            super::emit(code, p, rows, context, decoder, Some(&take), true);
            return;
        }
    }
    let ty = rows.ty();
    let out = format!("{p}out");
    let k = format!("{p}index");
    let success = rows.success(&out);
    let failure = rows.failure();
    writeln!(code, "let mut {out}: {ty} = vec_new();").unwrap();
    let current = initial
        .iter()
        .enumerate()
        .map(|(i, v)| {
            let name = format!("{p}current{i}");
            writeln!(code, "let mut {name} = {v};").unwrap();
            name
        })
        .collect::<Vec<_>>();
    let row = rows.row(&current);
    let test = match guard {
        Guard::Learned(tree) => {
            let expr = function::expression(tree, &current, context, &k);
            format!("let {p}halt = {expr}; if {p}halt")
        }
        Guard::Function(name) => {
            let args = current
                .iter()
                .chain(context)
                .chain(std::iter::once(&k))
                .cloned()
                .collect::<Vec<_>>()
                .join(", ");
            format!("let {p}halt = {name}({args}); if {p}halt")
        }
        Guard::Simple(rule) => {
            let (a, b) = operands(rule, &current, context);
            format!("if {a} {} {b}", symbol(rule.op))
        }
        Guard::Decision(tree) => {
            let expr = predicate::expression(tree, &current, context, &k);
            format!("let {p}halt = {expr}; if {p}halt")
        }
    };
    let check = format!("if {out}.len() > {limit} {{return {failure};}}");
    writeln!(
        code,
        "let mut {k}: usize = 0;
        while {k} < {limit}
        invariant {k} <= {limit}
        decreases {limit} - {k} {{
            {test} {{ {check} return {success}; }}
            let {p}ready = vec_try_reserve(&mut {out}, 1);
            if !{p}ready {{ return {failure}; }}
            vec_push(&mut {out}, {row});"
    )
    .unwrap();
    advance(code, p, context, decoder, &current, true);
    writeln!(
        code,
        "{k} = {k} + 1; }}
        {check}
        {success}"
    )
    .unwrap();
}

// For an arbitrary pure test, probe a bounded prefix before materializing.
// Reuse the indexed decoder if the count is now known. Never size a
// reservation from an untrusted, potentially machine-sized step budget.
fn scan(
    code: &mut String,
    p: &str,
    rows: Rows,
    context: &[String],
    d: &Decoder,
    name: &str,
    initial: &[String],
) {
    let prefix = format!("{p}scan");
    let index = format!("{prefix}index");
    let args = initial
        .iter()
        .enumerate()
        .map(|(i, x)| {
            let slot = format!("{prefix}row{i}");
            writeln!(code, "let mut {slot} = {x};").unwrap();
            slot
        })
        .collect::<Vec<_>>();
    let call = args
        .iter()
        .chain(context)
        .chain(std::iter::once(&index))
        .cloned()
        .collect::<Vec<_>>()
        .join(", ");
    writeln!(
        code,
        "let mut {index}:usize=0;
        while {index} < {p}limit && {index}<1024
        invariant {index} <= {p}limit
        decreases {p}limit - {index} {{
            if {name}({call}) {{ break; }}"
    )
    .unwrap();
    advance(code, &prefix, context, d, &args, true);
    writeln!(
        code,
        "{index}={index}+1; }}
        if {index} < 1024 || {index} == {p}limit {{"
    )
    .unwrap();
    super::emit(code, p, rows, context, d, Some(&index), true);
    writeln!(code, "\n}} else {{").unwrap();
}
