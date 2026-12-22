//! Run checked functions on given inputs and compare their exact results.
use super::super::options::{decimal, qualified};
use super::super::{fit, refuse, Ctx, Format, FAILURE, SUCCESS};
use super::explore::{returned, Row};
use super::layout::{display, type_name, Layout};
use super::{data, review};
use crate::compiler;
use crate::package::Package;
use makoto_core::{FnId, QName, Ty};
use makoto_interp::Interpreter;
use num_bigint::BigInt;
use serde_json::{json, Value as Json};
use std::fmt::Write;
use std::path::PathBuf;

const LIMITS: (usize, usize) = (256, 256);

struct Options {
    item: QName,
    learned: Option<QName>,
    model: Option<PathBuf>,
    input: Option<String>,
    inputs: Option<PathBuf>,
    max_error: Option<BigInt>,
}

impl Options {
    fn parse(args: &[String]) -> Result<Self, String> {
        let (mut item, mut learned, mut model) = (None, None, None);
        let (mut input, mut inputs, mut max_error) = (None, None, None);
        let mut evaluate = false;
        let mut it = args.iter().map(String::as_str);
        while let Some(flag) = it.next() {
            if flag == "--evaluate" && !evaluate {
                evaluate = true;
                continue;
            }
            let value = it
                .next()
                .filter(|v| !v.is_empty() && !v.starts_with("--"))
                .ok_or_else(|| format!("expected a value after `{flag}`"))?;
            match flag {
                "--item" if item.is_none() => item = Some(qualified(value)?),
                "--as" if learned.is_none() => learned = Some(qualified(value)?),
                "--model" if model.is_none() => model = Some(PathBuf::from(value)),
                "--input" if input.is_none() && inputs.is_none() => input = Some(value.to_owned()),
                "--inputs" if input.is_none() && inputs.is_none() => {
                    inputs = Some(PathBuf::from(value));
                }
                "--max-error" if max_error.is_none() => {
                    let n = decimal(value).filter(|n| *n >= BigInt::default());
                    max_error = Some(n.ok_or("--max-error takes a nonnegative decimal integer")?);
                }
                _ => return Err(format!("unexpected or repeated evaluation option `{flag}`")),
            }
        }
        if input.is_none() && inputs.is_none() {
            return Err("--evaluate requires --input JSON_ROW or --inputs FILE".into());
        }
        if learned.is_none() && (model.is_some() || max_error.is_some()) {
            return Err("--model and --max-error compare with --as MODULE::FN".into());
        }
        Ok(Self {
            item: item.ok_or("--evaluate requires --item MODULE::FN")?,
            learned,
            model,
            input,
            inputs,
            max_error,
        })
    }
}

/// An eligible function in a checked package.
struct Function<'a> {
    package: &'a Package,
    name: &'a QName,
    id: FnId,
    layout: Layout,
}

impl<'a> Function<'a> {
    fn find(package: &'a Package, name: &'a QName) -> Result<Self, String> {
        let p = package.program();
        let id = fit::measurable(p, name)?;
        Ok(Self {
            package,
            name,
            id,
            layout: Layout::new(p, id, LIMITS)?,
        })
    }

    /// Check the contract on every row as well. A learned function that
    /// violates its own specification has no usable answer.
    fn run(&self, rows: &[Row]) -> Result<Vec<Row>, String> {
        let interp = Interpreter::new(self.package.program()).map_err(|e| e.to_string())?;
        interp
            .with_function_runner(self.id, |call| {
                rows.iter()
                    .enumerate()
                    .map(|(i, x)| {
                        let run = call(&self.layout.arguments(x)).map_err(|e| e.to_string())?;
                        returned(self.name, &self.layout, x, run)?.ok_or_else(|| {
                            format!("input row {i} violates the precondition of {}", self.name)
                        })
                    })
                    .collect()
            })
            .map_err(|e| e.to_string())?
    }

    fn identity(&self) -> Json {
        json!({
            "item": self.name.to_string(),
            "sources": self.package.inventory.tree,
            "review_digest": review::candidate(self.package),
        })
    }
}

fn values(types: &[Ty], row: &[BigInt]) -> Vec<Json> {
    types
        .iter()
        .zip(row)
        .map(|(ty, n)| match ty {
            Ty::Bool => json!(*n != BigInt::default()),
            _ => json!(n.to_string()),
        })
        .collect()
}

fn shown(types: &[Ty], row: &[BigInt]) -> String {
    let items: Vec<_> = types.iter().zip(row).map(|(t, n)| display(t, n)).collect();
    if items.len() == 1 {
        items[0].clone()
    } else {
        format!("[{}]", items.join(", "))
    }
}

fn list(row: &[BigInt]) -> String {
    let items: Vec<_> = row.iter().map(ToString::to_string).collect();
    if items.len() == 1 {
        items[0].clone()
    } else {
        format!("[{}]", items.join(", "))
    }
}

pub(in super::super) fn command(ctx: &Ctx, args: &[String]) -> Result<i32, String> {
    let options = Options::parse(args)?;
    Ok(run(ctx, &options).err().unwrap_or(SUCCESS))
}

fn run(ctx: &Ctx, options: &Options) -> Result<(), i32> {
    let fail = |message: String| refuse(ctx, message);
    let package = ctx.load().ok_or(FAILURE)?;
    compiler::check(ctx, &package)?;
    let original = Function::find(&package, &options.item).map_err(fail)?;
    let layout = &original.layout;
    let rows = match (&options.input, &options.inputs) {
        (Some(text), _) => data::row(text, &layout.inputs).map(|row| vec![row]),
        (None, Some(path)) => data::rows(path, &layout.inputs),
        (None, None) => unreachable!("checked options"),
    }
    .map_err(fail)?;
    let expected = original.run(&rows).map_err(fail)?;
    let (inputs, outputs) = (&layout.inputs, &layout.outputs);
    let names = |types: &[Ty]| types.iter().map(type_name).collect::<Vec<_>>();
    let mut report = json!({
        "schema": "makoto.learn.evaluate.v1",
        "original": original.identity(),
        "input_types": names(inputs), "output_types": names(outputs),
    });
    let human = ctx.reporter.format() == Format::Human;
    let mut out = String::new();
    let Some(name) = &options.learned else {
        let mut items = Vec::with_capacity(rows.len());
        for (x, y) in rows.iter().zip(&expected) {
            writeln!(
                out,
                "{}({}) = {}",
                options.item,
                shown(inputs, x).trim_matches(['[', ']']),
                shown(outputs, y)
            )
            .unwrap();
            items.push(json!({"input": values(inputs, x), "output": values(outputs, y)}));
        }
        report["rows"] = json!(items);
        if human {
            ctx.reporter.text(out);
        } else {
            ctx.reporter.record("learn", json!({"report": report}));
        }
        return Ok(());
    };

    let saved = match &options.model {
        Some(directory) => {
            let other = Ctx::new(directory.clone(), ctx.reporter);
            let saved = other.load().ok_or(FAILURE)?;
            compiler::check(&other, &saved)?;
            Some(saved)
        }
        None => None,
    };
    let learned = Function::find(saved.as_ref().unwrap_or(&package), name).map_err(fail)?;
    if learned.layout.inputs != *inputs || learned.layout.outputs != *outputs {
        return Err(fail(format!(
            "{} and {name} need matching input and output coordinates",
            options.item
        )));
    }
    let actual = learned.run(&rows).map_err(fail)?;
    let (mut maximum, mut total, mut exact) = (BigInt::default(), BigInt::default(), 0);
    let mut items = Vec::with_capacity(rows.len());
    for ((x, y), z) in rows.iter().zip(&expected).zip(&actual) {
        let signed: Row = z.iter().zip(y).map(|(z, y)| z - y).collect();
        let absolute: Row = signed
            .iter()
            .map(|e| BigInt::from(e.magnitude().clone()))
            .collect();
        let zero = absolute.iter().all(|e| *e == BigInt::default());
        exact += usize::from(zero);
        total += absolute.iter().sum::<BigInt>();
        maximum = maximum.max(absolute.iter().max().expect("an output").clone());
        writeln!(
            out,
            "input {}\n  original {}\n  learned  {}\n  error    {}",
            shown(inputs, x),
            shown(outputs, y),
            shown(outputs, z),
            list(&signed)
        )
        .unwrap();
        items.push(json!({
            "input": values(inputs, x), "original": values(outputs, y),
            "learned": values(outputs, z),
            "signed_error": signed.iter().map(ToString::to_string).collect::<Vec<_>>(),
            "absolute_error": absolute.iter().map(ToString::to_string).collect::<Vec<_>>(),
            "exact": zero,
        }));
    }
    let met = options.max_error.as_ref().map(|limit| maximum <= *limit);
    report["learned"] = learned.identity();
    report["rows"] = json!(items);
    report["comparison"] = json!({
        "inputs": rows.len(), "exact": exact,
        "max_error": maximum.to_string(), "total_error": total.to_string(),
        "limit": options.max_error.as_ref().map(ToString::to_string), "within_limit": met,
    });
    if human {
        writeln!(
            out,
            "{exact} of {} inputs exact, maximum error {maximum}, total error {total}.",
            rows.len()
        )
        .unwrap();
        ctx.reporter.text(out);
    } else {
        ctx.reporter.record("learn", json!({"report": report}));
    }
    if met == Some(false) {
        let limit = options.max_error.as_ref().expect("a limit");
        return Err(fail(format!(
            "maximum error {maximum} exceeds --max-error {limit}"
        )));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn evaluation_needs_one_input_source_and_a_target_for_comparisons() {
        let parse = |text: &str| {
            let args: Vec<String> = text.split_whitespace().map(str::to_owned).collect();
            Options::parse(&args)
        };
        for good in [
            "--evaluate --item m::f --input [1]",
            "--evaluate --item m::f --inputs rows.json",
            "--evaluate --item m::f --as m::g --model out --input [1] --max-error 0",
        ] {
            assert!(parse(good).is_ok(), "{good}");
        }
        for bad in [
            "--evaluate --item m::f",
            "--evaluate --input [1]",
            "--evaluate --item m::f --input [1] --inputs rows.json",
            "--evaluate --item m::f --input [1] --max-error 1",
            "--evaluate --item m::f --input [1] --model out",
            "--evaluate --item m::f --as m::g --input [1] --max-error -1",
            "--evaluate --evaluate --item m::f --input [1]",
            "--evaluate --item m::f --input [1] --samples 5",
        ] {
            assert!(parse(bad).is_err(), "{bad}");
        }
    }
}
