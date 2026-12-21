//! Share one sequence decoder between the graph pool and tree fold.
//! Inference consumes its own previous row. An exact stop table can
//! store terminal states. It never stores entire training sequences.
mod function;
mod handoff;
mod predicate;
mod stop;
mod stream;

use super::{hidden_emit::clipped, rows::Rows};
use makoto_core::{Func, IntTy, ParamMode, Ty};
use makoto_learn::sequence::{
    function::Function,
    predicate::Predicate,
    stop::Stop,
    stream::{Length, Source},
    Decoder, Head,
};
use serde_json::{json, Value};
use std::fmt::Write;
pub(super) use stream::{graph_count, tree_count};

pub(super) fn has_steps(f: &Func) -> bool {
    f.params.last().is_some_and(|a| {
        a.mode == ParamMode::Value && f.locals[a.local.index()].ty == Ty::Int(IntTy::Usize)
    })
}

pub(super) fn steps(row: &Value, i: usize) -> Result<makoto_interp::Value, String> {
    let n = row["steps"]
        .as_u64()
        .ok_or_else(|| format!("expected unsigned integer steps at input {i}"))?;
    Ok(makoto_interp::Value::int(i128::from(n), IntTy::Usize))
}

#[derive(Clone, Copy)]
pub(super) enum End<'a, P = &'a Predicate, F = &'a Function> {
    Byte,
    Count(Length),
    Stop(Stop, Option<&'a str>),
    Predicate(P, Option<&'a str>),
    // The last flag requires a symbolic guard with no terminal table.
    Learned(F, Option<&'a str>, bool),
    Function(&'a makoto_core::QName, Option<&'a str>),
}

impl End<'_, Predicate, Function> {
    pub fn read(&self) -> End<'_> {
        match self {
            Self::Byte => End::Byte,
            Self::Function(name, arg) => End::Function(name, *arg),
            Self::Count(length) => End::Count(*length),
            Self::Stop(rule, arg) => End::Stop(*rule, *arg),
            Self::Learned(tree, arg, symbolic) => End::Learned(tree, *arg, *symbolic),
            Self::Predicate(tree, arg) => End::Predicate(tree, *arg),
        }
    }
}

#[derive(Clone, Copy)]
pub(super) struct Readout<'a> {
    pub decoder: &'a Decoder,
    pub end: End<'a>,
}

impl Readout<'_> {
    pub fn count(self) -> Option<Length> {
        match self.end {
            End::Count(length) => Some(length),
            _ => None,
        }
    }

    pub fn byte_length(self) -> bool {
        matches!(self.end, End::Byte)
    }

    pub fn emit(
        self,
        code: &mut String,
        p: &str,
        rows: Rows,
        context: &[String],
        count: Option<&str>,
        optimize: bool,
    ) {
        match self.end {
            End::Learned(tree, limit, _) => stop::emit(
                code,
                p,
                rows,
                context,
                self.decoder,
                (stop::Guard::Learned(tree), limit),
                optimize,
            ),
            End::Function(name, limit) => stop::emit(
                code,
                p,
                rows,
                context,
                self.decoder,
                (stop::Guard::Function(&name.name), limit),
                optimize,
            ),
            End::Stop(rule, limit) => stop::emit(
                code,
                p,
                rows,
                context,
                self.decoder,
                (stop::Guard::Simple(rule), limit),
                optimize,
            ),
            End::Predicate(tree, limit) => stop::emit(
                code,
                p,
                rows,
                context,
                self.decoder,
                (stop::Guard::Decision(tree), limit),
                optimize,
            ),
            End::Count(_) | End::Byte => {
                emit(code, p, rows, context, self.decoder, count, optimize)
            }
        }
    }

    // A pure function of the position needs neither hidden state nor
    // feedback. The initial row must agree with the transition at zero.
    pub fn position_only(self) -> bool {
        self.count().is_some() && position_only(self.decoder)
    }

    pub fn optimization(self) -> Option<&'static str> {
        if matches!(self.end, End::Function(..)) {
            self.decoder.indexable().then_some("scanned-function")
        } else if let End::Learned(tree, _, _) = self.end {
            function::plan(tree, self.decoder).map(|_| "indexed-function")
        } else if let End::Stop(rule, _) = self.end {
            rule.stride(self.decoder).map(|_| "indexed-stop")
        } else if let End::Predicate(tree, _) = self.end {
            predicate::plan(tree, self.decoder).map(|_| "indexed-predicate")
        } else if self.position_only() {
            Some("position-sequence")
        } else if self.byte_length() && handoff::supported(self.decoder) {
            Some("indexed-handoff")
        } else if self.count().is_some() && stream::period_two(self.decoder).is_some() {
            Some("paired-sequence")
        } else {
            self.decoder.indexable().then_some("indexed-sequence")
        }
    }

    pub fn record(self, params: &mut Value, pooling: &str) {
        let decoder = self.decoder;
        let head = |h: &Head| json!({"weights":h.weights,"bias":h.bias});
        params["output_length"] = json!("sequence");
        params["output_scope"] = json!("sequence");
        params["pooling"] = json!(pooling);
        params["decoder"] = json!({
            "kind":"autoregressive",
            "initial":decoder.initial.iter().map(head).collect::<Vec<_>>(),
            "transition":decoder.transition.iter().map(head).collect::<Vec<_>>(),
            "transition_inputs":["context","previous_row","index"],
        });
        let data = &mut params["decoder"];
        if !self.byte_length() {
            data["limit"] = Value::Null;
            data["index"] = json!("low-byte");
        }
        match self.end {
            End::Stop(rule, limit) => {
                params["output_length"] = json!("stop");
                params["stop"] = stop::record(rule, limit);
            }
            End::Learned(tree, limit, symbolic) => {
                params["output_length"] = json!(if symbolic { "generalize" } else { "function" });
                params["function"] = function::record(tree, limit, self.decoder);
                if symbolic {
                    params["function"]["symbolic"] = json!(tree.is_symbolic());
                }
            }
            End::Function(name, limit) => {
                params["output_length"] = json!("predicate");
                let budget = limit.map_or_else(
                    || json!(makoto_learn::sequence::predicate::DEFAULT_LIMIT),
                    |_| json!("steps"),
                );
                params["predicate"] = json!({"before_emit":true,"function":name.to_string(),"index":"usize","limit":budget});
            }
            End::Predicate(tree, limit) => {
                params["output_length"] = json!("predicate");
                params["predicate"] = predicate::record(tree, limit);
            }
            End::Count(length) => {
                let (source, field) = match length.source {
                    Source::Nodes => ("nodes", None),
                    Source::Edges => ("edges", None),
                    Source::Constant => ("constant", None),
                    Source::Feature(j) => ("feature-sum", Some(j)),
                    Source::Horizon => ("steps", None),
                };
                params["output_length"] = json!("stream");
                params["count"] = json!({"source":source,"scale":length.scale,"bias":length.bias});
                if let Some(j) = field {
                    params["count"]["feature"] = json!(j);
                }
            }
            End::Byte => {
                data["limit"] = json!(u8::MAX);
                data["length"] = head(&decoder.length);
            }
        }
    }
}

fn position_only(d: &Decoder) -> bool {
    d.initial.iter().zip(&d.transition).all(|(a, h)| {
        a.weights.iter().all(|&w| w == 0)
            && h.weights[..h.weights.len() - 1].iter().all(|&w| w == 0)
            && a.bias.clamp(0, 255) == h.bias.clamp(0, 255)
    })
}

// Repeatedly adding a constant of fixed sign and saturating is equivalent
// to saturating once after adding index * constant. This substitution
// cannot be used with cross-channel, context or time-dependent updates.
fn translation(h: &Head, slot: usize) -> bool {
    h.weights
        .iter()
        .enumerate()
        .all(|(i, &w)| w == i32::from(i == slot))
}

pub(super) fn emit(
    code: &mut String,
    p: &str,
    rows: Rows,
    context: &[String],
    decoder: &Decoder,
    stream_length: Option<&str>,
    optimize: bool,
) {
    let head = |code: &mut String, name: &str, h: &Head| {
        clipped(code, name, &[(&h.weights, context)], h.bias, true)
    };
    let stream = stream_length.is_some();
    let length = stream_length.map(str::to_owned).unwrap_or_else(|| {
        let v = head(code, &format!("{p}length"), &decoder.length);
        format!("{v} as usize")
    });
    let ty = rows.ty();
    let failure = rows.failure();
    let count = format!("{p}count");
    let out = format!("{p}out");
    let k = format!("{p}index");
    writeln!(code, "let {count} = {length};").unwrap();
    if optimize {
        // Avoid the reserve and decoder setup on an empty sequence.
        let empty = rows.success("vec_new()");
        writeln!(code, "if {count} == 0 {{return {empty};}}").unwrap();
    }
    writeln!(
        code,
        "let mut {out}: {ty} = vec_new();
        let {p}ready = vec_try_reserve(&mut {out}, {count});
        if !{p}ready {{ return {failure}; }}"
    )
    .unwrap();
    let initial: Vec<_> = decoder
        .initial
        .iter()
        .enumerate()
        .map(|(c, h)| head(code, &format!("{p}first{c}"), h))
        .collect();
    if optimize && !stream && handoff::emit(code, p, rows, context, decoder, &initial) {
        return;
    }
    if stream && optimize {
        if let Some(other) = stream::period_two(decoder) {
            let second = other
                .iter()
                .enumerate()
                .map(|(c, h)| head(code, &format!("{p}other{c}"), h))
                .collect::<Vec<_>>();
            stream::pairs(code, p, rows, &initial, &second);
            return;
        }
    }
    // A scalar countdown can miss every equality guard and saturate
    // at zero for an arbitrarily long suffix. Materialize that suffix
    // with checked block copies rather than a push per byte.
    if stream
        && optimize
        && !rows.array
        && rows.width == 1
        && translation(&decoder.transition[0], context.len())
        && decoder.transition[0].bias == -1
    {
        let seed = &initial[0];
        writeln!(
            code,
            "let {p}prefix = {seed} as usize;
             let mut {k}:usize = 0;
             while {k} < {count} && {k} < {p}prefix
             invariant {k}<={count}
             invariant {count}<=capacity({out})
             decreases {count}-{k} {{
                 if {out}.len()>={count} {{return {failure};}}
                 let {p}item = ({p}prefix - {k}) as u8;
                 vec_push(&mut {out},{p}item);
                 {k}={k}+1;
             }}
             let {p}block=[0u8;64];"
        )
        .unwrap();
        stream::blocks(code, p, rows, 64);
        return;
    }
    let positional = stream && optimize && position_only(decoder);
    let indexed = optimize && decoder.indexable();
    let current: Vec<_> = (0..rows.width).map(|c| format!("{p}current{c}")).collect();
    if !indexed && !positional {
        for (name, value) in current.iter().zip(&initial) {
            writeln!(code, "let mut {name} = {value};").unwrap();
        }
    }
    writeln!(
        code,
        "let mut {k}: usize = 0;
        while {k} < {count}
        invariant {k} <= {count}
        invariant {count} <= capacity({out})
        decreases {count} - {k} {{
        if {out}.len() >= {count} {{return {failure};}}"
    )
    .unwrap();

    if positional {
        let pos = format!("{p}position");
        writeln!(code, "let {pos}={k} as% u8;").unwrap();
        let items = decoder
            .transition
            .iter()
            .enumerate()
            .map(|(c, h)| {
                clipped(
                    code,
                    &format!("{p}at{c}"),
                    &[(
                        &h.weights[h.weights.len() - 1..],
                        std::slice::from_ref(&pos),
                    )],
                    h.bias,
                    true,
                )
            })
            .collect::<Vec<_>>();
        let row = rows.row(&items);
        writeln!(code, "vec_push(&mut {out},{row});").unwrap();
    } else if indexed {
        debug_assert!(decoder.indexable());
        let decreasing_count = |c: usize| {
            !stream && decoder.initial[c] == decoder.length && decoder.transition[c].bias == -1
        };
        if (0..rows.width).any(|c| !decreasing_count(c) && decoder.transition[c].bias != 0) {
            if stream {
                writeln!(
                    code,
                    "let {p}offset = if {k} > 255 {{255u8}} else {{{k} as u8}};"
                )
                .unwrap();
            } else {
                writeln!(code, "let {p}offset = {k} as u8;").unwrap();
            }
        }
        let mut items = vec![];
        for (c, h) in decoder.transition.iter().enumerate() {
            let y = if decreasing_count(c) {
                format!("(({count} - {k}) as u8)")
            } else {
                let values = [initial[c].clone(), format!("{p}offset")];
                clipped(
                    code,
                    &format!("{p}at{c}"),
                    &[(&[1, h.bias], &values)],
                    0,
                    true,
                )
            };
            items.push(y);
        }
        let row = rows.row(&items);
        writeln!(code, "vec_push(&mut {out}, {row});").unwrap();
    } else {
        let row = rows.row(&current);
        writeln!(code, "vec_push(&mut {out}, {row});").unwrap();
        advance(code, p, context, decoder, &current, stream);
    }
    let bad_length = if stream {
        format!("!= {count}")
    } else {
        "> 255".into()
    };
    writeln!(
        code,
        "{k} = {k} + 1; }}
        if {out}.len() {bad_length} {{return {failure};}}"
    )
    .unwrap();
    code.push_str(&rows.success(&out));
}

fn advance(
    code: &mut String,
    p: &str,
    context: &[String],
    decoder: &Decoder,
    current: &[String],
    stream: bool,
) {
    let k = format!("{p}index");
    // Index 1 is the input to the first transition. Read the entire
    // previous row before assigning any of the next row's components.
    let pos = format!("{p}position");
    if decoder
        .transition
        .iter()
        .any(|h| h.weights.last() != Some(&0))
    {
        let cast = if stream { "as%" } else { "as" };
        writeln!(code, "let {pos} = ({k} + 1) {cast} u8;").unwrap();
    }
    let mut inputs = context.to_vec();
    inputs.extend_from_slice(current);
    inputs.push(pos);
    for (c, h) in decoder.transition.iter().enumerate() {
        let prev = &current[c];
        let value = match (translation(h, context.len() + c), h.bias) {
            (true, -1) => format!("if {prev} > 0 {{ {prev} - 1 }} else {{ 0u8 }}"),
            (true, 1) => format!("if {prev} < 255 {{ {prev} + 1 }} else {{ 255u8 }}"),
            // Two byte inputs fit a u16 even when the new position
            // reaches 255. A single saturation implements their sum.
            (_, 0)
                if h.weights.iter().all(|&w| matches!(w, 0 | 1))
                    && h.weights.iter().filter(|&&w| w == 1).count() == 2 =>
            {
                let mut terms = h
                    .weights
                    .iter()
                    .zip(&inputs)
                    .filter_map(|(&w, x)| (w == 1).then_some(x));
                let (a, b) = (terms.next().unwrap(), terms.next().unwrap());
                let name = format!("{p}step{c}");
                writeln!(code, "let {name} = ({a} as u16) + ({b} as u16);").unwrap();
                format!("if {name} > 255 {{ 255u8 }} else {{ {name} as u8 }}")
            }
            _ => clipped(
                code,
                &format!("{p}step{c}"),
                &[(&h.weights, &inputs)],
                h.bias,
                true,
            ),
        };
        writeln!(code, "let {p}next{c} = {value};").unwrap();
    }
    for (c, name) in current.iter().enumerate() {
        writeln!(code, "{name} = {p}next{c};").unwrap();
    }
}

#[test]
fn index_lowering_requires_a_constant_translation_of_the_same_channel() {
    let mut h = Head {
        weights: vec![0, 0, 1, 0],
        bias: -1,
    };
    assert!(translation(&h, 2));
    assert!(!translation(&h, 1));
    for i in 0..4 {
        h.weights[i] += 1;
        assert!(!translation(&h, 2));
        h.weights[i] -= 1;
    }
}
