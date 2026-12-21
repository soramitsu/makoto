//! Lower inferred pre-emission functions. Position tests use the full
//! usize even though autoregressive position inputs remain byte-valued.
use super::{predicate, Decoder};
use makoto_learn::sequence::function::{Feature, Function, Key, Test, DEFAULT_LIMIT};
use serde_json::{json, Value};
use std::fmt::Write;

fn node(rule: &Function, width: usize, channels: usize) -> Value {
    match rule {
        Function::Leaf(b) => json!(b),
        Function::Table(keys) => json!({"default":false,"stops":keys.iter().map(|k|
            json!({"index":k.index,"row":k.row,"context":k.context})).collect::<Vec<_>>()}),
        Function::Branch { test, yes, no } => {
            let check = match *test {
                Test::Byte(t) => predicate::record_test(t),
                Test::AtLeast { base, offset } => {
                    json!({"op":">=","base":base.map(predicate::feature),"offset":offset})
                }
                Test::Deadline {
                    context,
                    row,
                    offset,
                } => json!({
                    "op":"deadline","context":&context[..width],"row":&row[..channels],"offset":offset
                }),
                Test::Modulo {
                    feature,
                    modulus,
                    remainder,
                } => json!({
                    "op":"modulo", "feature":predicate::feature(feature),
                    "modulus":modulus,"remainder":remainder
                }),
                Test::At(n) => json!({"op":"at","index":n}),
                Test::Bit(i) => json!({"op":"index-bit","bit":i}),
            };
            json!({"test":check,"yes":node(yes,width,channels),"no":node(no,width,channels)})
        }
    }
}

pub(super) fn record(rule: &Function, limit: Option<&str>, decoder: &Decoder) -> Value {
    let budget = limit.map_or_else(|| json!(DEFAULT_LIMIT), |_| json!("steps"));
    json!({"before_emit":true,"limit":budget,"index":"usize","tree":node(rule, decoder.length.weights.len(), decoder.initial.len())})
}

fn threshold(
    base: Option<Feature>,
    offset: usize,
    row: &[String],
    ctx: &[String],
    k: &str,
) -> String {
    match base {
        Some(x) => format!(
            "({} as usize) + {offset}usize",
            predicate::operand(x, row, ctx, k)
        ),
        None => format!("{offset}usize"),
    }
}

// The validated offset leaves space even when every input byte is
// 255. Keep the summation order identical in the per-step and hoisted forms.
fn deadline(
    context: &[u8],
    row: &[u8],
    offset: usize,
    values: &[String],
    ctx: &[String],
) -> String {
    ctx.iter()
        .zip(context)
        .chain(values.iter().zip(row))
        .filter(|(_, w)| **w != 0)
        .map(|(x, w)| format!("({x} as usize) * {w}usize"))
        .chain(std::iter::once(format!("{offset}usize")))
        .collect::<Vec<_>>()
        .join(" + ")
}

fn condition(test: Test, row: &[String], ctx: &[String], k: &str) -> String {
    match test {
        Test::Byte(t) => predicate::test_expression(t, row, ctx, k),
        Test::AtLeast { base, offset } => {
            format!("{k} >= {}", threshold(base, offset, row, ctx, k))
        }
        Test::Deadline {
            context,
            row: weights,
            offset,
        } => {
            format!("{k} >= {}", deadline(&context, &weights, offset, row, ctx))
        }
        Test::Modulo {
            feature,
            modulus,
            remainder,
        } => {
            let x = predicate::operand(feature, row, ctx, k);
            format!("({x} % {modulus}u8) == {remainder}u8")
        }
        Test::At(n) => format!("{k} == {n}usize"),
        Test::Bit(i) => format!("({k} & {}usize) != 0", 1usize << i),
    }
}

// Sorted keys are lexicographic. Split on the first column where the
// endpoints differ, keeping equal ranges together. A leaf still checks
// every column so unseen states always continue.
// For a fixed row, use (row,context) alone and return its earliest
// terminal position or the supplied limit. Otherwise include the index
// in the key and return a Boolean decision.
fn lookup(keys: &[&Key], fields: &[&str], limit: Option<&str>) -> String {
    let get = |key: &Key, col: usize| match col + usize::from(limit.is_some()) {
        0 => key.index,
        n if n <= key.row.len() => usize::from(key.row[n - 1]),
        n => usize::from(key.context[n - key.row.len() - 1]),
    };
    match keys {
        [] => limit.unwrap_or("false").to_owned(),
        [only] => {
            let check = fields
                .iter()
                .enumerate()
                .map(|(i, x)| format!("{x} == {}", get(only, i)))
                .collect::<Vec<_>>()
                .join(" && ");
            match limit {
                Some(n) => format!("if {check} {{ {}usize }} else {{ {n} }}", only.index),
                None => check,
            }
        }
        _ => {
            let first = keys[0];
            let last = keys[keys.len() - 1];
            let col = (0..fields.len())
                .find(|&i| get(first, i) != get(last, i))
                .expect("distinct terminal states");
            let middle = get(keys[keys.len() / 2], col);
            let pivot = if middle == get(first, col) {
                middle + 1
            } else {
                middle
            };
            let split = keys.partition_point(|k| get(k, col) < pivot);
            let a = lookup(&keys[..split], fields, limit);
            let b = lookup(&keys[split..], fields, limit);
            format!("if {} < {pivot} {{ {a} }} else {{ {b} }}", fields[col])
        }
    }
}

pub(super) fn expression(rule: &Function, row: &[String], ctx: &[String], k: &str) -> String {
    match rule {
        Function::Leaf(b) => b.to_string(),
        Function::Table(keys) => {
            let fields = std::iter::once(k)
                .chain(row.iter().chain(ctx).map(String::as_str))
                .collect::<Vec<_>>();
            lookup(&keys.iter().collect::<Vec<_>>(), &fields, None)
        }
        Function::Branch { test, yes, no } => {
            let check = condition(*test, row, ctx, k);
            match (&**yes, &**no) {
                (Function::Leaf(true), Function::Leaf(false)) => check,
                (Function::Leaf(false), Function::Leaf(true)) => format!("!({check})"),
                _ => format!(
                    "if {check} {{ {} }} else {{ {} }}",
                    expression(yes, row, ctx, k),
                    expression(no, row, ctx, k)
                ),
            }
        }
    }
}

pub(super) enum Plan<'a> {
    Events(Vec<Test>),
    Deadlines(&'a [Key]),
}

// Only the channels actually used by a guard need to be invariant.
// The others may evolve, including in cross-channel recurrences.
pub(super) fn plan<'a>(rule: &'a Function, d: &Decoder) -> Option<Plan<'a>> {
    let fixed = |i: usize| {
        d.transition
            .get(i)
            .is_some_and(|h| h.bias == 0 && super::translation(h, d.length.weights.len() + i))
    };
    if let Function::Table(keys) = rule {
        return (0..d.initial.len())
            .all(fixed)
            .then_some(Plan::Deadlines(keys));
    }
    let tests = rule.any_of()?;
    let safe = tests
        .iter()
        .all(|t| t.can_precompute(d, d.length.weights.len()));
    safe.then_some(Plan::Events(tests))
}

pub(super) fn count(
    code: &mut String,
    p: &str,
    row: &[String],
    ctx: &[String],
    limit: &str,
    plan: Plan<'_>,
) -> String {
    let tests = match plan {
        Plan::Events(tests) => tests,
        Plan::Deadlines(keys) => {
            let mut by_state: Vec<_> = keys.iter().collect();
            by_state.sort_unstable_by_key(|k| (&k.row, &k.context, k.index));
            by_state.dedup_by(|a, b| a.row == b.row && a.context == b.context);
            let fields = row
                .iter()
                .chain(ctx)
                .map(String::as_str)
                .collect::<Vec<_>>();
            let hit = lookup(&by_state, &fields, Some(limit));
            writeln!(
                code,
                "let {p}deadline = {hit};
                let {p}until=if {p}deadline<{limit} {{ {p}deadline }} else {{ {limit} }};"
            )
            .unwrap();
            return format!("{p}until");
        }
    };
    let mut n = limit.to_owned();
    for (i, &test) in tests.iter().enumerate() {
        let hit = match test {
            Test::Byte(_) | Test::Modulo { .. } => format!(
                "if {} {{0usize}} else {{{n}}}",
                condition(test, row, ctx, "0usize")
            ),
            Test::Deadline {
                context,
                row: weights,
                offset,
            } => deadline(&context, &weights, offset, row, ctx),
            Test::AtLeast { base, offset } => threshold(base, offset, row, ctx, "0usize"),
            Test::At(x) => format!("{x}usize"),
            Test::Bit(bit) => format!("{}usize", 1usize << bit),
        };
        let next = format!("{p}until{i}");
        writeln!(
            code,
            "let {p}hit{i} = {hit};
            let {next}=if {p}hit{i}<{n} {{ {p}hit{i} }} else {{ {n} }};"
        )
        .unwrap();
        n = next;
    }
    n
}

#[cfg(test)]
mod tests {
    use super::*;
    use makoto_core::{FnId, IntTy};
    use makoto_front::{check_linked_package_as, LanguageProfile, Options};
    use makoto_interp::{Interpreter, Outcome, Value as V};
    use makoto_learn::sequence::Head;

    #[test]
    fn first_hit_only_requires_invariance_of_referenced_channels() {
        let head = |weights| Head { weights, bias: 0 };
        let mut decoder = Decoder {
            length: head(vec![0]),
            initial: vec![head(vec![1]), head(vec![0])],
            transition: vec![head(vec![0, 1, 0, 0]), head(vec![0, 1, 1, 1])],
        };
        let guard = |test| Function::Branch {
            test,
            yes: Box::new(Function::Leaf(true)),
            no: Box::new(Function::Leaf(false)),
        };
        let modulo = |i| {
            guard(Test::Modulo {
                feature: Feature::Channel(i),
                modulus: 7,
                remainder: 3,
            })
        };
        let deadline = |i: usize| {
            let mut row = [0; 8];
            row[i] = 3;
            guard(Test::Deadline {
                context: [2, 0, 0, 0],
                row,
                offset: 263,
            })
        };
        for rule in [modulo(0), deadline(0)] {
            assert!(matches!(plan(&rule, &decoder), Some(Plan::Events(_))));
        }
        for rule in [
            modulo(1),
            deadline(1),
            guard(Test::AtLeast {
                base: Some(Feature::Index),
                offset: 257,
            }),
        ] {
            assert!(plan(&rule, &decoder).is_none());
        }
        decoder.transition[0].bias = 1;
        assert!(plan(&modulo(0), &decoder).is_none());
        assert!(plan(&deadline(0), &decoder).is_none());
    }

    #[test]
    fn deadlines_keep_the_first_match_and_test_every_column() {
        let head = |weights| Head { weights, bias: 0 };
        let mut d = Decoder {
            length: head(vec![0]),
            initial: vec![head(vec![1])],
            transition: vec![head(vec![0, 1, 0])],
        };
        let key = |index, a, b| Key {
            index,
            row: vec![a],
            context: vec![b],
        };
        let table = Function::Table(vec![
            key(0, 3, 9),
            key(2, 4, 1),
            key(256, 4, 7),
            key(300, 4, 1),
        ]);
        let r = vec!["a".to_string()];
        let x = vec!["b".to_string()];
        let mut body = String::new();
        let name = count(&mut body, "t", &r, &x, "limit", plan(&table, &d).unwrap());
        d.transition[0].bias = 1;
        assert!(plan(&table, &d).is_none());
        let generic = expression(&table, &r, &x, "limit");
        let bit = condition(Test::Bit(8), &r, &x, "limit");
        let src = format!(
            "fn deadline(a:u8,b:u8,limit:usize)->usize {{ {body} {name} }}
        fn halt(a:u8,b:u8,limit:usize)->bool {{ {generic} }}
        fn high(a:u8,b:u8,limit:usize)->bool {{ {bit} }}
        fn main(){{}}"
        );
        let p = check_linked_package_as(
            LanguageProfile::V0_2,
            &[("src/main.mkt", src.as_bytes())],
            &Options::default(),
            &[],
        )
        .unwrap()
        .program;
        let id = |name| FnId(p.fns.iter().position(|f| f.name.name == name).unwrap() as u32);
        Interpreter::new(&p).unwrap().with_allocation_runner(|run|{
            for (a,b,limit,want,stop) in [
                (3,9,0,0,true),(3,8,0,0,false),(4,1,300,2,true),(4,1,257,2,false),
                (4,7,256,256,true),(4,7,255,255,false),(4,7,300,256,false),
                (5,7,509,509,false),(4,2,3,3,false),(4,1,1,1,false)
            ]{
                let args=[V::int(a,IntTy::U8),V::int(b,IntTy::U8),V::int(limit,IntTy::Usize)];
                for (name,result) in [("deadline",V::int(want,IntTy::Usize)),("halt",V::Bool(stop)),("high",V::Bool(limit&256!=0))]{
                    assert!(matches!(run(id(name),&args,&[]).unwrap().outcome,Outcome::Returned(v) if v==result),"{name} at {args:?}");
                }
            }
        }).unwrap();
    }
}
