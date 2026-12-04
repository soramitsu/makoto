// The extracted Rust emits real i128/u64 words. This observer stops exactly
// at the interpreter call and records tags, argument positions and magnitudes.
use std::cell::RefCell;
use std::io::{self, Read};
// CELL LIMIT
#[derive(Debug)]
enum IntTy {
    U64,
    Usize,
}
#[derive(Debug)]
enum Value {
    Int(i128, IntTy),
    Array(Vec<Value>),
    Bool(bool),
}
#[derive(Debug)]
enum Outcome {
    Returned(Value),
}
struct Kernel {
    interpreter: Observer,
    contradiction: usize,
}
struct Observer;
struct Run {
    outcome: Outcome,
}
fn kernel() -> Result<Kernel, String> {
    Ok(Kernel {
        interpreter: Observer,
        contradiction: 17,
    })
}
thread_local! {static CAPTURE: RefCell<Option<String>> = const {RefCell::new(None)};}
impl Observer {
    fn run_function(
        &self,
        id: usize,
        args: &[Value],
        hosts: &[()],
        _: &mut io::Sink,
    ) -> Result<Run, String> {
        if id != 17 || !hosts.is_empty() {
            return Err("call target".into());
        }
        let [Value::Array(data), Value::Array(ws), Value::Int(cols, IntTy::Usize)] = args else {
            return Err("argument tags".into());
        };
        let words = |xs: &[Value]| -> Result<String, String> {
            xs.iter()
                .map(|x| match x {
                    Value::Int(n, IntTy::U64) if u64::try_from(*n).is_ok() => Ok(n.to_string()),
                    _ => Err("coefficient or weight tag".into()),
                })
                .collect::<Result<Vec<_>, _>>()
                .map(|v| v.join(","))
        };
        CAPTURE.with(|v| {
            v.replace(Some(format!("{cols}/{}/{}", words(ws)?, words(data)?)))
                .map_or(Ok(()), |_| Err("duplicate call".to_string()))
        })?;
        Ok(Run {
            outcome: Outcome::Returned(Value::Bool(true)),
        })
    }
}
// EXTRACTED
type Check = fn(&[Vec<i128>], &[u64]) -> Result<bool, String>;
fn main() {
    let checks: &[Check] = &[/* CHECKS */];
    let check = checks[std::env::args().nth(1).unwrap().parse::<usize>().unwrap()];
    let mut input = String::new();
    io::stdin().read_to_string(&mut input).unwrap();
    for line in input.lines() {
        let fields: Vec<_> = line.split('/').collect();
        let rows = fields[1]
            .split(';')
            .take(fields[0].parse::<usize>().unwrap())
            .map(|s| {
                s.split(',')
                    .filter(|s| !s.is_empty())
                    .map(|s| s.parse::<i128>().unwrap())
                    .collect()
            })
            .collect::<Vec<_>>();
        let weights = fields[2]
            .split(',')
            .filter(|s| !s.is_empty())
            .map(|s| s.parse().unwrap())
            .collect::<Vec<_>>();
        let result = check(&rows, &weights);
        println!(
            "{}",
            match (result, CAPTURE.with(|v| v.take())) {
                (Ok(true), Some(s)) => s,
                (Ok(false), None) => "reject".into(),
                (Err(s), None) if s.contains("matrix cells") => "limit".into(),
                _ => "invalid call".into(),
            }
        );
    }
}
