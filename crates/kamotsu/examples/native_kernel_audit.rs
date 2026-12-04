//! Opt-in audit adapter. Dump the validated Core of the embedded Makoto
//! source or run its unchanged functions with concrete unsigned inputs.
use makoto_core::{FnId, IntTy, QName};
use makoto_interp::{Interpreter, Limits, Outcome, Value};
use serde::Deserialize;
use serde_json::{json, Value as Json};
use std::io::{self, BufRead};

const SOURCE: &[u8] = include_bytes!("../src/native_proof/kernel.mkt");

#[derive(Deserialize)]
#[serde(tag = "op", rename_all = "snake_case", deny_unknown_fields)]
enum Call {
    AddAt {
        digits: [u64; 7],
        offset: u64,
        value: u64,
    },
    AddProduct {
        digits: [u64; 7],
        lo: u64,
        hi: u64,
        weight: u64,
    },
    Greater {
        left: [u64; 7],
        right: [u64; 7],
    },
    Contradiction {
        cells: Vec<u64>,
        weights: Vec<u64>,
        columns: u64,
    },
}

fn array(values: &[u64]) -> Value {
    Value::Array(values.iter().copied().map(word).collect())
}
fn word(v: u64) -> Value {
    Value::Int(i128::from(v), IntTy::U64)
}
fn size(v: u64) -> Value {
    Value::Int(i128::from(v), IntTy::Usize)
}

fn main() -> Result<(), String> {
    let files = [("src/main.mkt", SOURCE)];
    let opts = makoto_front::Options {
        package: "native_arithmetic_kernel".into(),
        granted: Some(Default::default()),
    };
    let program = makoto_front::check_package(&files, &opts)
        .map_err(|e| e.render(&makoto_front::source_map(&files)))?
        .program;
    if std::env::args().nth(1).as_deref() == Some("--core") {
        println!(
            "{}",
            program.to_canonical_json().map_err(|e| e.to_string())?
        );
        return Ok(());
    }
    let mut limits = Limits::default();
    let mut options = std::env::args().skip(1);
    while let Some(option) = options.next() {
        let amount = options.next().ok_or("missing audit limit")?;
        match option.as_str() {
            "--max-steps" => limits.max_steps = amount.parse().map_err(|_| "invalid step limit")?,
            "--max-depth" => {
                limits.max_call_depth = amount.parse().map_err(|_| "invalid depth limit")?
            }
            _ => return Err(format!("unknown audit option {option}")),
        }
    }
    let interp = Interpreter::new(&program)
        .map_err(|e| e.to_string())?
        .with_limits(limits)
        .with_contract_checking(false);
    for line in io::stdin().lock().lines() {
        let call: Call =
            serde_json::from_str(&line.map_err(|e| e.to_string())?).map_err(|e| e.to_string())?;
        let (name, args) = match call {
            Call::AddAt {
                digits,
                offset,
                value,
            } => ("add_at", vec![array(&digits), size(offset), word(value)]),
            Call::AddProduct {
                digits,
                lo,
                hi,
                weight,
            } => (
                "add_product",
                vec![array(&digits), word(lo), word(hi), word(weight)],
            ),
            Call::Greater { left, right } => ("greater", vec![array(&left), array(&right)]),
            Call::Contradiction {
                cells,
                weights,
                columns,
            } => (
                "contradiction",
                vec![array(&cells), array(&weights), size(columns)],
            ),
        };
        let id = program
            .fns
            .iter()
            .position(|f| f.name == QName::new("main", name))
            .ok_or_else(|| format!("missing kernel function {name}"))?;
        let run = interp
            .run_function(FnId(id as u32), &args, &[], &mut io::sink())
            .map_err(|e| e.to_string())?;
        let Outcome::Returned(Value::Bool(ok)) = run.outcome else {
            return Err(format!("non-Boolean result: {:?}", run.outcome));
        };
        let digits: Option<Vec<u64>> = match run.referents.first() {
            Some(Some(Value::Array(words))) => Some(
                words
                    .iter()
                    .map(|w| match w {
                        Value::Int(v, IntTy::U64) => u64::try_from(*v).map_err(|e| e.to_string()),
                        _ => Err("non-word in returned register".into()),
                    })
                    .collect::<Result<_, String>>()?,
            ),
            Some(None) | None => None,
            _ => return Err("unexpected reference result".into()),
        };
        let record: Json = json!({"ok":ok,"digits":digits,"steps":run.steps});
        println!("{record}");
    }
    Ok(())
}
