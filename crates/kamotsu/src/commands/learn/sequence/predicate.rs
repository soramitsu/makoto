//! Lower the learned Boolean tree into an ordinary Makoto expression.
//! A leaf answers "stop before this row?". The position is zero-based.
use super::Decoder;
use makoto_learn::sequence::predicate::{Feature, Predicate, Test, DEFAULT_LIMIT};
use serde_json::{json, Value};
use std::fmt::Write;

pub(super) fn feature(f: Feature) -> Value {
    match f {
        Feature::Channel(i) => json!({"channel":i}),
        Feature::Context(i) => json!({"context":i}),
        Feature::Constant(n) => json!({"constant":n}),
        Feature::Index => json!({"index":"low-byte"}),
    }
}
pub(super) fn record_test(test: Test) -> Value {
    match test {
        Test::Eq(a, b) => json!({"op":"==","left":feature(a),"right":feature(b)}),
        Test::Le(a, b) => json!({"op":"<=","left":feature(a),"right":feature(b)}),
        Test::Bit(a, i) => json!({"op":"bit","left":feature(a),"bit":i}),
    }
}
fn node(tree: &Predicate) -> Value {
    match tree {
        Predicate::Leaf(x) => json!(x),
        Predicate::Branch { test, yes, no } => {
            let test = record_test(*test);
            json!({"test":test,"yes":node(yes),"no":node(no)})
        }
    }
}
pub(super) fn record(tree: &Predicate, limit: Option<&str>) -> Value {
    let limit = limit.map_or_else(|| json!(DEFAULT_LIMIT), |_| json!("steps"));
    json!({"before_emit":true,"limit":limit,"tree":node(tree)})
}

pub(super) fn operand(x: Feature, row: &[String], context: &[String], index: &str) -> String {
    match x {
        Feature::Channel(i) => row[i].clone(),
        Feature::Context(i) => context[i].clone(),
        Feature::Index => format!("({index} as% u8)"),
        Feature::Constant(n) => format!("{n}u8"),
    }
}
pub(super) fn test_expression(
    test: Test,
    row: &[String],
    context: &[String],
    index: &str,
) -> String {
    let get = |x| operand(x, row, context, index);
    match test {
        Test::Eq(a, b) => format!("{} == {}", get(a), get(b)),
        Test::Le(a, b) => format!("{} <= {}", get(a), get(b)),
        Test::Bit(a, i) => format!("({} & {}u8) != 0", get(a), 1u8 << i),
    }
}
pub(super) fn expression(
    tree: &Predicate,
    row: &[String],
    context: &[String],
    index: &str,
) -> String {
    match tree {
        Predicate::Leaf(b) => b.to_string(),
        Predicate::Branch { test, yes, no } => {
            let check = test_expression(*test, row, context, index);
            match (&**yes, &**no) {
                (Predicate::Leaf(true), Predicate::Leaf(false)) => check,
                (Predicate::Leaf(false), Predicate::Leaf(true)) => format!("!({check})"),
                _ => {
                    let when_true = expression(yes, row, context, index);
                    let when_false = expression(no, row, context, index);
                    format!("if {check} {{ {when_true} }} else {{ {when_false} }}")
                }
            }
        }
    }
}

#[derive(Debug, PartialEq)]
pub(super) struct Hit {
    channel: usize,
    threshold: u8,
    decreasing: bool,
    equality: bool,
}

// For a disjunction, only the earliest hit matters. An equality target
// behind the initial position is never reached. Unit steps cannot skip
// an attainable byte. Refuse cross-channel, drifting and index tests.
pub(super) fn plan(tree: &Predicate, d: &Decoder) -> Option<Vec<Hit>> {
    use Feature::{Channel, Constant};
    if !d.indexable() {
        return None;
    }
    tree.any_of()?
        .into_iter()
        .map(|test| {
            let (i, n, step) = match test {
                Test::Eq(Channel(i), Constant(n)) | Test::Eq(Constant(n), Channel(i)) => {
                    (i, n, None)
                }
                Test::Le(Channel(i), Constant(n)) => (i, n, Some(-1)),
                Test::Le(Constant(n), Channel(i)) => (i, n, Some(1)),
                _ => return None,
            };
            let bias = d.transition.get(i)?.bias;
            (matches!(bias, -1 | 1) && step.is_none_or(|s| s == bias)).then_some(Hit {
                channel: i,
                threshold: n,
                decreasing: bias < 0,
                equality: step.is_none(),
            })
        })
        .collect()
}

pub(super) fn count(
    code: &mut String,
    p: &str,
    initial: &[String],
    limit: &str,
    hits: &[Hit],
) -> String {
    let mut count = limit.to_owned();
    for (i, h) in hits.iter().enumerate() {
        let value = initial[h.channel].as_str();
        let target = format!("{}u8", h.threshold);
        let (high, low) = if h.decreasing {
            (value, target.as_str())
        } else {
            (target.as_str(), value)
        };
        let unreachable = if h.equality { &count } else { "0usize" };
        let next = format!("{p}until{i}");
        writeln!(code,"let {p}gap{i} = if {high} >= {low} {{({high} - {low}) as usize}} else {{{unreachable}}};
            let {next} = if {p}gap{i} < {count} {{{p}gap{i}}} else {{{count}}};").unwrap();
        count = next;
    }
    count
}

#[cfg(test)]
mod tests {
    use super::*;
    use makoto_learn::sequence::Head;
    use Feature::{Channel, Constant, Context, Index};
    fn branch(test: Test, yes: Predicate, no: Predicate) -> Predicate {
        Predicate::Branch {
            test,
            yes: Box::new(yes),
            no: Box::new(no),
        }
    }
    #[test]
    fn branches_keep_low_index_bits_context_and_stop_polarity() {
        use Predicate::Leaf;
        let test = branch(
            Test::Bit(Index, 7),
            branch(Test::Eq(Context(0), Channel(1)), Leaf(false), Leaf(true)),
            Leaf(false),
        );
        assert_eq!(
            expression(&test, &["a".into(), "b".into()], &["seed".into()], "k"),
            "if ((k as% u8) & 128u8) != 0 { !(seed == b) } else { false }"
        );
        let meta = record(&test, None);
        assert_eq!(meta["tree"]["test"]["bit"], 7);
        assert_eq!(meta["limit"], DEFAULT_LIMIT);
    }
    #[test]
    fn first_hits_require_an_or_chain_and_steps_that_cannot_skip_targets() {
        use Predicate::Leaf;
        let h = Head {
            weights: vec![1],
            bias: 0,
        };
        let mut d = Decoder {
            length: h.clone(),
            initial: vec![h],
            transition: vec![Head {
                weights: vec![0, 1, 0],
                bias: -1,
            }],
        };
        let eq = Test::Eq(Channel(0), Constant(3));
        let test = branch(eq, Leaf(true), Leaf(false));
        assert!(plan(&test, &d).unwrap()[0].equality);
        for other in [
            Test::Le(Constant(7), Channel(0)),
            Test::Bit(Index, 1),
            Test::Eq(Channel(0), Context(0)),
        ] {
            assert!(plan(&branch(other, Leaf(true), test.clone()), &d).is_none());
        }
        assert!(plan(&branch(eq, test.clone(), Leaf(false)), &d).is_none());
        d.transition[0].bias = -2;
        assert!(plan(&test, &d).is_none());
    }
}
