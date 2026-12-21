//! Machine-sized count expressions and block emission for periodic rows.
use super::{Decoder, Head, Length, Rows, Source, Ty};
use crate::commands::learn::recursive::Layout;
use std::fmt::Write;

fn scale(code: &mut String, p: &str, rows: Rows, rule: Length, mut x: String) -> String {
    let fail = rows.failure();
    if rule.source == Source::Constant {
        return format!("{}usize", rule.bias);
    }
    if rule.scale > 1 {
        let factor = rule.scale;
        writeln!(
            code,
            "if {x} > usize::MAX / {factor}usize {{return {fail};}}
            let {p}scaled = {x} * {factor}usize;"
        )
        .unwrap();
        x = format!("{p}scaled");
    }
    let shift = rule.bias.unsigned_abs();
    if rule.bias > 0 {
        writeln!(
            code,
            "if {x} > usize::MAX - {shift}usize {{return {fail};}}"
        )
        .unwrap();
        format!("{x} + {shift}usize")
    } else if rule.bias < 0 {
        format!("if {x} >= {shift}usize {{ {x} - {shift}usize }} else {{0usize}}")
    } else {
        x
    }
}

pub(in crate::commands::learn) fn graph_count(
    code: &mut String,
    p: &str,
    rows: Rows,
    rule: Length,
    nodes: &[&str],
    src: &str,
    steps: &str,
) -> String {
    let x = match rule.source {
        Source::Constant => String::new(),
        Source::Horizon => steps.into(),
        Source::Nodes => format!("{}.len()", nodes[0]),
        Source::Edges => format!("{src}.len()"),
        Source::Feature(i) => {
            let field = nodes[i];
            let fail = rows.failure();
            let n = format!("{p}units");
            let j = format!("{p}vertex");
            writeln!(
                code,
                "let mut {n}=0usize;
                let mut {j}=0usize;
                while {j} < {field}.len()
                invariant {j} <= {field}.len()
                decreases {field}.len()-{j} {{
                let {p}unit={field}[{j}] as usize;
                if {p}unit > usize::MAX - {n} {{return {fail};}}
                {n}={n}+{p}unit;
                {j}={j}+1;
                }}"
            )
            .unwrap();
            n
        }
    };
    scale(code, p, rows, rule, x)
}

/// Keep the count separate from the clipped, packed hidden channels. A
/// scalar recursive helper is eligible for the same explicit fold stack.
/// MAX is never a materializable Vec length, so it can carry failure up.
#[allow(clippy::too_many_arguments)]
pub(in crate::commands::learn) fn tree_count(
    code: &mut String,
    helper: &mut String,
    p: &str,
    rows: Rows,
    rule: Length,
    args: &[&str],
    layout: &Layout,
    ty: &str,
) -> String {
    let x = match rule.source {
        Source::Constant => String::new(),
        Source::Edges => unreachable!("tree length validated by fit_tree"),
        Source::Horizon => args[1].into(),
        source => {
            let fail = rows.failure();
            writeln!(
                helper,
                "fn {p}size(node:&{ty}, remaining:u64)->usize decreases remaining {{
                if remaining==0 {{return usize::MAX;}}"
            )
            .unwrap();
            for (j, &link) in layout.links.iter().enumerate() {
                let field = &layout.fields[link].0;
                writeln!(
                    helper,
                    "let sub{j}=match node.{field} {{
                    Some(child)=>{p}size(&(*child),remaining-1),
                    None=>0usize,
                }};"
                )
                .unwrap();
            }
            let unit = if let Source::Feature(i) = source {
                let (_, (field, t)) = layout
                    .fields
                    .iter()
                    .enumerate()
                    .filter(|(j, _)| !layout.links.contains(j))
                    .nth(i)
                    .unwrap();
                if *t == Ty::Bool {
                    format!("if node.{field} {{1usize}} else {{0usize}}")
                } else {
                    if matches!(t,Ty::Int(k) if k.signed()) {
                        writeln!(helper, "if node.{field}<0 {{return usize::MAX;}}").unwrap();
                    }
                    format!("node.{field} as usize")
                }
            } else {
                "1usize".into()
            };
            // Store statements prevent explicit-stack lowering in both
            // execution engines. Keep each partial sum in its own slot.
            writeln!(helper, "let n0={unit};").unwrap();
            for j in 0..layout.links.len() {
                writeln!(
                    helper,
                    "if sub{j}>usize::MAX-n{j} {{return usize::MAX;}}
                    let n{}=n{j}+sub{j};",
                    j + 1
                )
                .unwrap();
            }
            writeln!(helper, "n{} }}", layout.links.len()).unwrap();
            let n = format!("{p}units");
            writeln!(
                code,
                "let {n}={p}size(&{},u64::MAX);
                if {n}==usize::MAX {{return {fail};}}",
                args[0]
            )
            .unwrap();
            n
        }
    };
    scale(code, p, rows, rule, x)
}

// A period-two rollout can be copied in blocks. Substitute the first
// row into the transition, then do that once more. Equality is sufficient
// only when no intermediate clamp is active on the whole byte cube.
pub(super) fn period_two(d: &Decoder) -> Option<Vec<Head>> {
    let n = d.initial.first()?.weights.len();
    let in_range = |h: &Head| {
        let mut lo = h.bias;
        let mut hi = h.bias;
        for &w in &h.weights {
            lo += 255 * w.min(0);
            hi += 255 * w.max(0);
        }
        lo >= 0 && hi <= 255
    };
    if !d.valid(n) || !d.initial.iter().all(in_range) {
        return None;
    }
    let step = |row: &[Head]| {
        d.transition
            .iter()
            .map(|h| {
                if h.weights.last() != Some(&0) {
                    return None;
                }
                let mut y = Head {
                    weights: h.weights[..n].to_vec(),
                    bias: h.bias,
                };
                for (&w, prev) in h.weights[n..].iter().zip(row) {
                    y.bias += w * prev.bias;
                    for (a, b) in y.weights.iter_mut().zip(&prev.weights) {
                        *a += w * b;
                    }
                }
                in_range(&y).then_some(y)
            })
            .collect::<Option<Vec<_>>>()
    };
    let second = step(&d.initial)?;
    (step(&second)? == d.initial).then_some(second)
}

pub(super) fn pairs(code: &mut String, p: &str, rows: Rows, a: &[String], b: &[String]) {
    let pair = [rows.row(a), rows.row(b)];
    let block = [pair[0].as_str(), pair[1].as_str()].repeat(8).join(", ");
    let (out, n, k) = (format!("{p}out"), format!("{p}count"), format!("{p}index"));
    let fail = rows.failure();
    let success = rows.success(&out);
    // Avoid constructing a full block for a single requested row.
    let first = &pair[0];
    writeln!(
        code,
        "if {n} == 1 {{
            if {out}.len()>={n} {{return {fail};}}
            vec_push(&mut {out},{first});
            if {out}.len()!={n} {{return {fail};}}
            return {success};
        }}
        let {p}block=[{block}];
        let mut {k}:usize=0;
        "
    )
    .unwrap();
    blocks(code, p, rows, 16);
}

// At entry the prefix [0,k) has been produced, and room for n rows
// has been reserved. Check space before every bulk write, including
// an incomplete final block.
pub(super) fn blocks(code: &mut String, p: &str, rows: Rows, size: usize) {
    let (out, n, k, take) = (
        format!("{p}out"),
        format!("{p}count"),
        format!("{p}index"),
        format!("{p}take"),
    );
    let fail = rows.failure();
    let success = rows.success(&out);
    writeln!(
        code,
        "        while {n}-{k} >= {size}
        invariant {k}<={n}
        invariant {n}<=capacity({out})
        decreases {n}-{k} {{
            if {out}.len()>{n} || {size}>{n}-{out}.len() {{return {fail};}}
            vec_extend_from_slice(&mut {out},&{p}block[0..{size}]);
            {k}={k}+{size};
        }}
        let {take}={n}-{k};
        if {take}>0 {{
            if {take}>{size} || {out}.len()>{n} || {take}>{n}-{out}.len() {{return {fail};}}
            vec_extend_from_slice(&mut {out},&{p}block[0..{take}]);
        }}
        if {out}.len()!={n} {{return {fail};}}
        {success}"
    )
    .unwrap();
}

#[test]
fn periodicity_requires_no_clipping_drift_or_time_dependence() {
    let x = Head {
        weights: vec![1],
        bias: 0,
    };
    let mut d = Decoder {
        length: x.clone(),
        initial: vec![x],
        transition: vec![Head {
            weights: vec![1, -1, 0],
            bias: 0,
        }],
    };
    assert_eq!(
        period_two(&d).unwrap()[0],
        Head {
            weights: vec![0],
            bias: 0
        }
    );
    d.transition[0].weights[2] = 1;
    assert!(period_two(&d).is_none());
    d.transition[0].weights = vec![0, 1, 0];
    d.transition[0].bias = 1;
    assert!(period_two(&d).is_none());
    d.transition[0].weights = vec![0, -1, 0];
    d.transition[0].bias = 128;
    assert!(period_two(&d).is_none());
    d.transition[0].bias = 255;
    assert!(period_two(&d).is_some());
    d.initial[0].bias = 1;
    assert!(period_two(&d).is_none());
}
