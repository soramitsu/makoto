//! A bounded fold over arbitrary lengths. Omit unused reductions and the
//! loop itself when only the length and endpoints are needed.
use super::*;
use makoto_learn::ordered::{self, Fold, FOLDS};
use std::fmt::Write;

pub(super) fn load(
    sampling: &Sampling,
    t: Scalar,
    vector: bool,
    teacher: String,
    with_folds: bool,
) -> Result<Encoding, String> {
    let mut names = vec!["length", "first", "last", "min", "max", "nonzero"];
    let b = t.bounds();
    let mut bounds = vec![LENGTH, b, b, b, b, LENGTH];
    if let Some(sum) = t.sum() {
        names.push("sum");
        bounds.push(sum);
    }
    if with_folds {
        names.extend(FOLDS.map(Fold::name));
        bounds.extend([LENGTH; FOLDS.len()]);
    }
    let data = examples(sampling, |i, rng| {
        let n = match i {
            0 => 0,
            1 | 2 => 1,
            _ => 2 + rng.index(62) as usize,
        };
        let row: Vec<_> = (0..n)
            .map(|_| match i {
                1 => b.min,
                2 => b.max,
                _ => rng.scalar(t),
            })
            .collect();
        serde_json::json!(row)
    })?;
    let input_digest = input_digest(&data);
    let mut arguments = vec![];
    let mut rows = vec![];
    let mut remaining = MAX_VALUES;
    for value in data {
        let xs = values(t, &value, &mut remaining)?;
        let n = xs.len();
        let mut row = vec![
            n as i64,
            *xs.first().unwrap_or(&0),
            *xs.last().unwrap_or(&0),
            *xs.iter().min().unwrap_or(&0),
            *xs.iter().max().unwrap_or(&0),
            xs.iter().filter(|x| **x != 0).count() as i64,
        ];
        if t.sum().is_some() {
            row.push(xs.iter().sum());
        }
        if with_folds {
            row.extend(ordered::summarize(&xs));
        }
        rows.push(row);
        let xs = xs.into_iter().map(|x| t.value(x)).collect();
        arguments.push(vec![if vector {
            Value::Vec(xs, n as u64)
        } else {
            Value::Array(xs)
        }]);
    }
    Ok(Encoding {
        input_digest,
        rows,
        bounds,
        arguments,
        names: names.into_iter().map(String::from).collect(),
        emitter: Box::new(move |names, p, used, direct| {
            emit(t, names[0], p, used, &teacher, direct)
        }),
    })
}

fn emit(
    t: Scalar,
    x: &str,
    p: &str,
    used: &[bool],
    teacher: &str,
    direct: bool,
) -> (String, Vec<String>) {
    let mut code = format!("if {x}.len() > {MAX_LEN} {{ return {teacher}(&{x}); }}\n");
    if direct {
        code.clear();
    }
    let endpoint = |index: &str| {
        format!(
            "(if {x}.len() == 0 {{ 0i64 }} else {{ {} }})",
            t.expression(&format!("{x}[{index}]"))
        )
    };
    let mut col = vec![
        format!("({x}.len() as i64)"),
        endpoint("0"),
        endpoint(&format!("{x}.len() - 1")),
    ];
    let b = t.bounds();
    let mut invariants = String::new();
    let mut updates = String::new();
    let i = format!("{p}i");
    let v = format!("{p}v");
    let prev = format!("{p}prev");
    let mut need_prev = false;
    let first_fold = 6 + usize::from(t.sum().is_some());
    for (j, &needed) in used.iter().enumerate().skip(3) {
        let var = format!("{p}f{j}");
        col.push(if j < 5 {
            var.clone()
        } else {
            format!("({var} as i64)")
        });
        if !needed {
            continue;
        }
        let init = if j < 5 { &col[1] } else { "0i32" };
        writeln!(code, "let mut {var} = {init};").unwrap();
        if j < 5 {
            writeln!(invariants, "invariant {} <= {var} <= {}", b.min, b.max).unwrap();
            let op = if j == 3 { "<" } else { ">" };
            writeln!(updates, "if {v} {op} {var} {{ {var} = {v}; }}").unwrap();
        } else if j == 5 {
            writeln!(invariants, "invariant 0 <= {var} <= {i}").unwrap();
            writeln!(updates, "if {v} != 0 {{ {var} = {var} + 1; }}").unwrap();
        } else if j < first_fold {
            writeln!(
                invariants,
                "invariant {i} * ({}) <= {var} <= {i} * {}",
                b.min, b.max
            )
            .unwrap();
            writeln!(updates, "{var} = {var} + ({v} as i32);").unwrap();
        } else {
            use Fold::*;
            let fold = FOLDS[j - first_fold];
            need_prev |= fold != LongestNonzero;
            writeln!(invariants, "invariant 0 <= {var} <= {i}").unwrap();
            match fold {
                LongestNonzero | LongestEqual => {
                    let run = format!("{var}run");
                    writeln!(code, "let mut {run} = 0i32;").unwrap();
                    writeln!(invariants, "invariant 0 <= {run} <= {i}").unwrap();
                    // A first element equal to the initial previous value
                    // increments the zero-length run, also giving one.
                    let (continues, reset) = if fold == LongestNonzero {
                        (format!("{v} != 0"), 0)
                    } else {
                        (format!("{v} == {prev}"), 1)
                    };
                    writeln!(
                        updates,
                        "if {continues} {{ {run} = {run} + 1; }} else {{ {run} = {reset}; }}
                         if {run} > {var} {{ {var} = {run}; }}"
                    )
                    .unwrap();
                }
                NonzeroRuns => {
                    writeln!(
                        updates,
                        "if {prev} == 0 && {v} != 0 {{ {var} = {var} + 1; }}"
                    )
                    .unwrap();
                }
                pair => {
                    let op = match pair {
                        Rises => "<",
                        Drops => ">",
                        Changes => "!=",
                        EqualPairs => "==",
                        NondecreasingPairs => "<=",
                        NonincreasingPairs => ">=",
                        _ => unreachable!(),
                    };
                    writeln!(
                        updates,
                        "if {i} > 0 && {prev} {op} {v} {{ {var} = {var} + 1; }}"
                    )
                    .unwrap();
                }
            }
        }
    }
    if need_prev {
        writeln!(code, "let mut {prev} = 0i64;").unwrap();
        writeln!(updates, "{prev} = {v};").unwrap();
    }
    if !updates.is_empty() {
        let read = t.expression(&format!("{x}[{i}]"));
        writeln!(
            code,
            "let mut {i}: usize = 0;
            while {i} < {x}.len()
                invariant {i} <= {x}.len()
                {invariants}
                decreases {x}.len() - {i}
            {{
                let {v} = {read};
                {updates}
                {i} = {i} + 1;
            }}"
        )
        .unwrap();
    }
    (code, col)
}
