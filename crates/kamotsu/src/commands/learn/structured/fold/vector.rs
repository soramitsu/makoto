//! Carry up to four hidden bytes in a scalar return. A single recursive
//! call per child stays eligible for the interpreter and native fold stacks.
use super::*;
use crate::commands::learn::{rows, sequence};
use makoto_learn::hidden_fold::{self, MultiNetwork};
use makoto_learn::hidden_graph::MAX_WIDTH;
use makoto_learn::length::{self, Gate};
use sequence::{End, Readout};

pub(super) fn propose(
    t: &Training<'_>,
    layout: &Layout,
    forest: &Forest,
    labels: &[i64],
    steps: u64,
    fit: &mut Structured,
) -> Result<(), String> {
    let labels = labels.iter().map(|&y| y as u8).collect::<Vec<_>>();
    for width in t.hidden.widths(fit) {
        let net = hidden_fold::fit(&forest.nodes, &labels, width)?;
        let states = net.predict(&forest.nodes).ok_or("invalid vector fold")?;
        let error = states
            .iter()
            .zip(&labels)
            .map(|(a, b)| a.abs_diff(*b))
            .max()
            .unwrap_or(0);
        let predictions = forest.roots.iter().map(|&i| i64::from(states[i])).collect();
        let net = MultiNetwork {
            payload: net.payload,
            children: net.children,
            bias: net.bias,
            readout: vec![net.readout],
            output_bias: vec![net.output_bias],
        };
        let (body, helper, _) = emit(t, layout, &net, None, 0, None, None);
        let payload = layout
            .fields
            .iter()
            .enumerate()
            .filter(|(i, _)| !layout.links.contains(i))
            .map(|(_, f)| &f.0)
            .collect::<Vec<_>>();
        let links = layout
            .links
            .iter()
            .map(|&i| &layout.fields[i].0)
            .collect::<Vec<_>>();
        let params = json!({
            "architecture":if t.structure==Structure::Fold{"fold"}else{"auto"},
            "family":"fold","encoder":"hidden-fold","hidden_width":width,
            "features":payload,"links":links,"activation":"clamp_u8",
            "payload_weights":net.payload,"child_weights":net.children,"bias":net.bias,
            "readout":{"weights":net.readout[0],"bias":net.output_bias[0]},
            "training_nodes":labels.len(),"subtree_teacher_steps":steps,"subtree_max_error":error
        });
        fit.propose(params, width, predictions, body, Some(helper), None)?;
        if t.hidden == HiddenWidth::Adaptive && !fit.models.is_empty() {
            break;
        }
    }
    Ok(())
}

/// For root-only fits, obtain a label at every subtree. A per-node
/// teacher already supplies the entire postorder forest in one pass.
pub(super) fn multi(
    t: &Training<'_>,
    layout: &Layout,
    forest: &Forest,
    out: OutputLayout,
    fit: &mut Structured,
) -> Result<(), String> {
    let per_node = out.rows.is_some();
    let (observations, steps) = if per_node {
        (std::borrow::Cow::Borrowed(&fit.labels), fit.steps)
    } else {
        let (ys, steps) = observe_outputs(t.program, t.teacher, &forest.queries, Some(out), None)?;
        (std::borrow::Cow::Owned(ys), steps)
    };
    let labels = observations
        .chunks_exact(out.width)
        .map(|xs| xs.iter().map(|&x| x as u8).collect())
        .collect::<Vec<Vec<u8>>>();
    let sequences = (t.output_length != OutputLength::Aligned).then(|| fit.row_labels(out.width));
    let fields = layout
        .fields
        .iter()
        .enumerate()
        .filter(|(i, _)| !layout.links.contains(i))
        .map(|(_, x)| &x.0)
        .collect::<Vec<_>>();
    let links = layout
        .links
        .iter()
        .map(|&j| &layout.fields[j].0)
        .collect::<Vec<_>>();
    for width in 1..=MAX_WIDTH {
        if matches!(t.hidden,HiddenWidth::Fixed(n) if width!=n) {
            continue;
        }
        if matches!(
            fit.output_length,
            OutputLength::Sequence
                | OutputLength::Stream
                | OutputLength::Stop
                | OutputLength::Predicate
                | OutputLength::Function
                | OutputLength::Generalize
        ) {
            let sequences = sequences.as_ref().expect("sequence training labels");
            let mut fitted_models = Vec::new();
            if let Some(id) = t.stop_predicate {
                let limits = fit.horizons();
                let arg = limits.as_ref().and_then(|_| t.args.last().copied());
                for (network, decoder, generated) in custom::fit(t.program, id, |callback| {
                    makoto_learn::sequence::predicate::fit_tree_until(
                        &forest.nodes,
                        &forest.roots,
                        sequences,
                        width,
                        out.width,
                        limits.as_deref(),
                        callback,
                    )
                })? {
                    fitted_models.push((
                        network,
                        decoder,
                        End::Function(&t.program.func(id).name, arg),
                        generated,
                    ));
                }
            } else if matches!(
                fit.output_length,
                OutputLength::Function | OutputLength::Generalize
            ) {
                let limits = fit.horizons();
                let arg = limits.as_ref().and_then(|_| t.args.last().copied());

                let symbolic = fit.output_length == OutputLength::Generalize;
                let train = if symbolic {
                    makoto_learn::sequence::function::fit_tree_generalizing
                } else {
                    makoto_learn::sequence::function::fit_tree
                };
                for fitted in train(
                    &forest.nodes,
                    &forest.roots,
                    sequences,
                    width,
                    out.width,
                    limits.as_deref(),
                )? {
                    let generated = fitted
                        .predict_forest_flat(&forest.nodes, &forest.roots, limits.as_deref())
                        .ok_or("invalid tree function decoder")?;
                    fitted_models.push((
                        fitted.network,
                        fitted.decoder,
                        End::Learned(fitted.function, arg, symbolic),
                        generated,
                    ));
                }
            } else if fit.output_length == OutputLength::Predicate {
                let limits = fit.horizons();
                let arg = limits.as_ref().and_then(|_| t.args.last().copied());
                for fitted in makoto_learn::sequence::predicate::fit_tree(
                    &forest.nodes,
                    &forest.roots,
                    sequences,
                    width,
                    out.width,
                    limits.as_deref(),
                )? {
                    let generated = fitted
                        .predict_forest_flat(&forest.nodes, &forest.roots, limits.as_deref())
                        .ok_or("invalid tree predicate decoder")?;
                    fitted_models.push((
                        fitted.network,
                        fitted.decoder,
                        End::Predicate(fitted.predicate, arg),
                        generated,
                    ));
                }
            } else if fit.output_length == OutputLength::Stop {
                let limits = fit.horizons();
                let arg = limits.as_ref().and_then(|_| t.args.last().copied());
                for fitted in makoto_learn::sequence::stop::fit_tree(
                    &forest.nodes,
                    &forest.roots,
                    sequences,
                    width,
                    out.width,
                    limits.as_deref(),
                )? {
                    let generated = fitted
                        .predict_forest_flat(&forest.nodes, &forest.roots, limits.as_deref())
                        .ok_or("invalid tree stop decoder")?;
                    fitted_models.push((
                        fitted.network,
                        fitted.decoder,
                        End::Stop(fitted.stop, arg),
                        generated,
                    ));
                }
            } else if fit.output_length == OutputLength::Stream {
                let horizons = fit.horizons();
                for fitted in makoto_learn::sequence::stream::fit_tree(
                    &forest.nodes,
                    &forest.roots,
                    sequences,
                    width,
                    out.width,
                    horizons.as_deref(),
                )? {
                    let generated = fitted
                        .predict_forest_flat(&forest.nodes, &forest.roots, horizons.as_deref())
                        .ok_or("invalid tree stream")?;
                    fitted_models.push((
                        fitted.network,
                        fitted.decoder,
                        End::Count(fitted.count),
                        generated,
                    ));
                }
            } else {
                for fitted in makoto_learn::sequence::fit_tree(
                    &forest.nodes,
                    &forest.roots,
                    sequences,
                    width,
                    out.width,
                )? {
                    let generated = fitted
                        .predict_forest_flat(&forest.nodes, &forest.roots)
                        .ok_or("invalid tree decoder")?;
                    fitted_models.push((fitted.network, fitted.decoder, End::Byte, generated));
                }
            }
            for (network, decoder, end, generated) in fitted_models {
                let readout = Readout {
                    decoder: &decoder,
                    end: end.read(),
                };
                if generated.len() != sequences.len()
                    || generated
                        .iter()
                        .zip(sequences)
                        .any(|(xs, ys)| xs.len() != ys.len() * out.width)
                {
                    return Err("wrong predicted tree sequence length".into());
                }
                let net = &network;
                let (body, helper, alternative) =
                    emit(t, layout, net, Some(out), 0, None, Some(readout));
                let mut params = json!({
                    "architecture":if t.structure==Structure::Fold{"fold"}else{"auto"},
                    "family":"fold","encoder":"hidden-fold","hidden_width":width,"features":fields,"links":links,
                    "activation":"clamp_u8","payload_weights":net.payload,"child_weights":net.children,"bias":net.bias,
                    "training_nodes":forest.nodes.len(),"output_channels":out.width,"variable_length":true
                });
                readout.record(&mut params, "root");
                let predictions = generated.into_iter().flatten().map(i64::from).collect();
                fit.propose(
                    params,
                    width,
                    predictions,
                    body,
                    (!helper.is_empty()).then_some(helper),
                    alternative,
                )?;
            }
            if t.hidden == HiddenWidth::Adaptive && !fit.models.is_empty() {
                break;
            }
            continue;
        }
        let (net, gate, flat) = if let Some(sequences) = &sequences {
            let fitted =
                length::fit_tree(&forest.nodes, &forest.roots, sequences, width, out.width)?;
            let mut start = 0;
            for (&root, rows) in forest.roots.iter().zip(sequences) {
                let count: usize = forest.nodes[start..=root]
                    .iter()
                    .map(|node| fitted.gate.count(node.payload[fitted.gate.feature]))
                    .sum();
                if count != rows.len() {
                    return Err("wrong predicted tree length".into());
                }
                start = root + 1;
            }
            let flat = fitted
                .predict_flat(&forest.nodes)
                .ok_or("invalid tree emission model")?;
            (fitted.network, Some(fitted.gate), flat)
        } else {
            let net = hidden_fold::fit_multi(&forest.nodes, &labels, width)?;
            let flat = net
                .predict_flat(&forest.nodes)
                .ok_or("invalid tree output model")?;
            (net, None, flat)
        };
        let error = flat
            .iter()
            .zip(labels.iter().flatten())
            .map(|(&a, &b)| a.abs_diff(b))
            .max()
            .unwrap_or(0);
        let predictions = if per_node {
            flat.into_iter().map(i64::from).collect()
        } else {
            forest
                .roots
                .iter()
                .flat_map(|&r| {
                    flat[r * out.width..(r + 1) * out.width]
                        .iter()
                        .copied()
                        .map(i64::from)
                })
                .collect()
        };
        // A small initial reservation can avoid repeated growth. It is
        // only a hint, never a bound on inference depth or result size.
        let hint = labels.len().div_ceil(forest.roots.len()).min(64);
        let (body, helper, alternative) = emit(t, layout, &net, Some(out), hint, gate, None);
        let mut params = json!({
            "architecture":if t.structure==Structure::Fold{"fold"}else{"auto"},
            "family":"fold","encoder":"hidden-fold","hidden_width":width,"features":fields,"links":links,
            "activation":"clamp_u8","payload_weights":net.payload,"child_weights":net.children,"bias":net.bias,
            "readout":{"weights":net.readout,"bias":net.output_bias},
            "training_nodes":forest.nodes.len(),"subtree_teacher_steps":steps,"subtree_max_error":error,
            "output_scope":if per_node {"nodes"}else{"root"},
            "output_order":if per_node {Some("postorder")}else{None},
            "output_channels":out.width,"output_fields":out.record(t.program).map(|(_,fs)|fs),
            "variable_length":per_node
        });
        if let Some(gate) = gate {
            rows::record_gate(&mut params, gate);
            // The local score is meaningful only for emitted rows.
            params.as_object_mut().unwrap().remove("subtree_max_error");
        }
        fit.propose(params, width, predictions, body, Some(helper), alternative)?;
        if t.hidden == HiddenWidth::Adaptive && !fit.models.is_empty() {
            break;
        }
    }
    Ok(())
}

fn clipped(
    code: &mut String,
    name: &str,
    terms: impl Iterator<Item = (String, i32)>,
    bias: i32,
) -> String {
    let mut sum = vec![];
    for (x, w) in terms {
        match w {
            0 => (),
            1 => sum.push(x),
            _ => sum.push(format!("({x}) * ({w}i64)")),
        }
    }
    if sum.is_empty() {
        return format!("{}u8", bias.clamp(0, 255));
    }
    if bias != 0 {
        sum.push(format!("({bias}i64)"));
    }
    writeln!(code,"let {name} = {}; let {name}byte = if {name} < 0 {{ 0u8 }} else if {name} > 255 {{ 255u8 }} else {{ {name} as u8 }};",sum.join(" + ")).unwrap();
    format!("{name}byte")
}

/// Follow dependencies from all readouts through both child matrices.
/// A channel unused at the root may feed a visible channel at an ancestor.
fn live_channels(net: &MultiNetwork) -> Vec<bool> {
    let mut live = (0..net.bias.len())
        .map(|i| net.readout.iter().any(|row| row[i] != 0))
        .collect::<Vec<_>>();
    loop {
        let previous = live.clone();
        for matrix in &net.children {
            for (row, &needed) in matrix.iter().zip(&previous) {
                if needed {
                    for (slot, &w) in live.iter_mut().zip(row) {
                        *slot |= w != 0;
                    }
                }
            }
        }
        if previous == live {
            return live;
        }
    }
}

fn projection(weights: &[i32], bias: i32) -> Option<usize> {
    let mut terms = weights.iter().enumerate().filter(|(_, w)| **w != 0);
    match (bias, terms.next(), terms.next()) {
        (0, Some((i, 1)), None) => Some(i),
        _ => None,
    }
}

type Emission = (String, String, Option<(&'static str, String)>);
fn emit(
    t: &Training<'_>,
    layout: &Layout,
    net: &MultiNetwork,
    out: Option<OutputLayout>,
    hint: usize,
    gate: Option<Gate>,
    decoder: Option<Readout<'_>>,
) -> Emission {
    let TypeDef::Struct(record) = t.program.ty(layout.id) else {
        unreachable!()
    };
    let p = &t.prefix;
    let helper = format!("{p}fold");
    let width = net.payload.len();
    let live = live_channels(net);
    let rows = out.and_then(|o| o.rows).filter(|_| decoder.is_none());
    let packed_ty = if rows.is_some() || decoder.is_some() {
        "u64"
    } else {
        "u32"
    };
    let extra = if rows.is_some() { ", &mut output" } else { "" };
    let fields = layout
        .fields
        .iter()
        .enumerate()
        .filter(|(i, _)| !layout.links.contains(i))
        .map(|(_, f)| f)
        .collect::<Vec<_>>();
    // For sums of unsigned bytes, compute all wide sums first and clip once.
    // The packed child state and the addition have the same machine type.
    let unsigned = (gate.is_some() || decoder.is_some())
        && fields.iter().all(|(_, t)| *t == Ty::Int(IntTy::U8))
        && net.bias.iter().all(|&b| b == 0)
        && net
            .payload
            .iter()
            .chain(net.children.iter().flatten())
            .flatten()
            .all(|&w| matches!(w, 0 | 1));
    // An effect-free sum with nonnegative contributions is final as
    // soon as every hidden byte has reached 255. Keep the original
    // traversal for structural proofs and for per-node output streams.
    let saturation = (unsigned
        && !t.all_inputs
        && live.iter().all(|&used| used)
        && decoder.is_some_and(|d| matches!(d.end, End::Learned(..))))
    .then(|| (1u64 << (8 * width)) - 1);
    let step = |arg: &str, fuel: &str, root: bool| {
        let mut code = String::new();
        let payload = fields
            .iter()
            .map(|(name, ty)| {
                if *ty == Ty::Bool {
                    format!("(if {arg}.{name} {{ 1i64 }} else {{ 0i64 }})")
                } else if unsigned {
                    format!("({arg}.{name} as u64)")
                } else {
                    format!("({arg}.{name} as i64)")
                }
            })
            .collect::<Vec<_>>();
        if let Some(full) = saturation {
            let projections = net
                .payload
                .iter()
                .map(|weights| projection(weights, 0))
                .collect::<Option<Vec<_>>>();
            if let Some(mut ids) = projections {
                ids.sort_unstable();
                ids.dedup();
                let test = ids
                    .iter()
                    .map(|&i| format!("{arg}.{} == 255u8", fields[i].0))
                    .collect::<Vec<_>>()
                    .join(" && ");
                writeln!(code, "if {test} {{ return {full}u64; }}").unwrap();
            }
        }
        let mut children = vec![];
        for (j, &index) in layout.links.iter().enumerate() {
            let link = &layout.fields[index].0;
            let packed = format!("{p}child{j}");
            if rows.is_some()
                || net.children[j]
                    .iter()
                    .zip(&live)
                    .any(|(row, &needed)| needed && row.iter().any(|&w| w != 0))
            {
                writeln!(
                    code,
                    "let {packed} = match {arg}.{link} {{
                    Some({p}next) => {helper}(&(*{p}next), {fuel}{extra}), None => 0{packed_ty},
                }};"
                )
                .unwrap();
                if rows.is_some() {
                    writeln!(code, "if {packed} == u64::MAX {{ return u64::MAX; }}").unwrap();
                }
                if let Some(full) = saturation {
                    // Every parent channel must receive at least one byte
                    // from this child before we can skip later children.
                    if j + 1 < layout.links.len()
                        && net.children[j].iter().all(|row| row.contains(&1))
                    {
                        writeln!(code, "if {packed} == {full}u64 {{ return {full}u64; }}").unwrap();
                    }
                }
            }
            for i in 0..width {
                let shift = if i == 0 {
                    packed.clone()
                } else {
                    format!("({packed} >> {})", 8 * i)
                };
                children.push(if unsigned {
                    format!("({shift} & 255u64)")
                } else {
                    format!("(({shift} & 255{packed_ty}) as i64)")
                });
            }
        }
        let mut state = vec![];
        let mut clips = String::new();
        for (i, &needed) in live.iter().enumerate() {
            if !needed {
                state.push(String::from("0u8"));
                continue;
            }
            let terms = payload
                .iter()
                .cloned()
                .zip(net.payload[i].iter().copied())
                .chain(
                    children
                        .iter()
                        .cloned()
                        .zip(net.children.iter().flat_map(|m| m[i].iter().copied())),
                );
            let name = format!("{p}channel{i}");
            if unsigned {
                let terms = terms
                    .filter_map(|(x, w)| (w != 0).then_some(x))
                    .collect::<Vec<_>>();
                if terms.is_empty() {
                    state.push("0u8".into());
                    continue;
                }
                writeln!(code, "let {name} = {};", terms.join(" + ")).unwrap();
                writeln!(
                    clips,
                    "let {name}byte = if {name} > 255 {{255u8}} else {{{name} as u8}};"
                )
                .unwrap();
                state.push(format!("{name}byte"));
            } else {
                state.push(clipped(&mut code, &name, terms, net.bias[i]));
            }
        }
        code.push_str(&clips);
        let values = if root || rows.is_some() {
            net.readout
                .iter()
                .zip(&net.output_bias)
                .enumerate()
                .map(|(i, (row, &b))| {
                    if b == 0 {
                        // A single byte, or the positive difference of two
                        // bytes, needs neither a wide sum nor an upper clamp.
                        let mut terms = row.iter().enumerate().filter(|(_, w)| **w != 0);
                        match (terms.next(), terms.next(), terms.next()) {
                            (Some((c, 1)), None, _) => return state[c].clone(),
                            (Some((a, 1)), Some((b, -1)), None)
                            | (Some((b, -1)), Some((a, 1)), None) => {
                                let (x, y) = (&state[a], &state[b]);
                                let name = format!("{p}result{i}byte");
                                writeln!(
                                    code,
                                    "let {name} = if {x} > {y} {{ {x} - {y} }} else {{ 0u8 }};"
                                )
                                .unwrap();
                                return name;
                            }
                            _ => {}
                        }
                    }
                    let terms = state
                        .iter()
                        .map(|v| format!("({v} as i64)"))
                        .zip(row.iter().copied());
                    clipped(&mut code, &format!("{p}result{i}"), terms, b)
                })
                .collect::<Vec<_>>()
        } else {
            vec![]
        };
        if root {
            match out.and_then(|o| o.record(t.program)) {
                Some((name, fields)) => {
                    let pairs = fields
                        .iter()
                        .zip(&values)
                        .map(|(k, v)| format!("{k}: {v}"))
                        .collect::<Vec<_>>()
                        .join(", ");
                    write!(code, "{name} {{ {pairs} }}").unwrap();
                }
                None if out.is_some() => write!(code, "[{}]", values.join(", ")).unwrap(),
                None => code.push_str(&values[0]),
            }
        } else {
            if let Some(r) = rows {
                let row = r.row(&values);
                if let Some(gate) = gate {
                    let feature = if unsigned {
                        format!("{arg}.{}", fields[gate.feature].0)
                    } else {
                        payload[gate.feature].clone()
                    };
                    code.push_str(&rows::append(
                        gate, &feature, &row, "output", "u64::MAX", p, None,
                    ));
                } else {
                    writeln!(
                        code,
                        "let ready = vec_try_reserve(&mut output, 1);
                    if !ready {{ return u64::MAX; }}
                    vec_push(&mut output, {row});"
                    )
                    .unwrap();
                }
            }
            let packed = state
                .iter()
                .enumerate()
                .filter(|(i, _)| live[*i])
                .map(|(i, v)| {
                    if i == 0 && unsigned {
                        format!("({v} as {packed_ty})")
                    } else {
                        format!("({v} as {packed_ty}) * {}{packed_ty}", 1u32 << (8 * i))
                    }
                })
                .collect::<Vec<_>>();
            if packed.is_empty() {
                write!(code, "0{packed_ty}").unwrap();
            } else {
                code.push_str(&packed.join(" + "));
            }
        }
        code
    };
    let recursive = step("node", "remaining - 1", false);
    let arg = t.args[0];
    let mut alternative = None;
    let mut count_helper = String::new();
    // A count can use a raw tree feature while every emitted byte depends
    // only on the index. Keep both candidate implementations single-pass,
    // even if the shorter training trees favor the recurrent loop. Retain
    // the original call graph for structural all-input proofs.
    let omit_fold = !t.all_inputs && decoder.is_some_and(|d| d.position_only());
    let (body, param, effect) = if let Some(d) = decoder {
        let rows = out.and_then(|o| o.rows).expect("owned sequence");
        let mut prelude = String::new();
        // A leaf has zero child states. If the length selects a direct
        // payload channel, a zero field proves no allocation is needed.
        if let Some(channel) =
            projection(&d.decoder.length.weights, d.decoder.length.bias).filter(|_| d.byte_length())
        {
            if let Some(field) = projection(&net.payload[channel], net.bias[channel]) {
                let (name, ty) = &fields[field];
                if matches!(ty, Ty::Int(_)) {
                    write!(prelude, "if {arg}.{name} == 0").unwrap();
                    for &j in &layout.links {
                        let link = &layout.fields[j].0;
                        write!(
                            prelude,
                            " && (match {arg}.{link} {{ Some(_) => false, None => true, }})"
                        )
                        .unwrap();
                    }
                    writeln!(prelude, " {{ return {}; }}", rows.success("vec_new()")).unwrap();
                }
            }
        }
        let context = if omit_fold {
            vec!["0u8".to_string(); width]
        } else {
            writeln!(prelude, "let {p}state = {helper}(&{arg}, u64::MAX);").unwrap();
            (0..width)
                .map(|i| {
                    let name = format!("{p}context{i}");
                    let bits = if i == 0 {
                        format!("{p}state")
                    } else {
                        format!("({p}state >> {})", 8 * i)
                    };
                    writeln!(prelude, "let {name} = ({bits} & 255u64) as u8;").unwrap();
                    name
                })
                .collect::<Vec<_>>()
        };
        let count_start = prelude.len();
        let length = d.count().map(|rule| {
            sequence::tree_count(
                &mut prelude,
                &mut count_helper,
                p,
                rows,
                rule,
                &t.args,
                layout,
                &record.name.name,
            )
        });
        if let Some(method) = d.optimization() {
            let mut fast = if d.position_only() {
                prelude[count_start..].to_owned()
            } else {
                prelude.clone()
            };
            if matches!(
                d.end,
                End::Stop(_, Some(_))
                    | End::Predicate(_, Some(_))
                    | End::Learned(_, Some(_), _)
                    | End::Function(_, Some(_))
            ) || d.count().is_some_and(|rule| {
                rule.source == makoto_learn::sequence::stream::Source::Horizon
                    && rule.bias <= 0
                    && rule.scale == 1
            }) {
                // No output can depend on a tree when the requested length is zero.
                fast.insert_str(
                    0,
                    &format!(
                        "if {}==0 {{return {};}}\n",
                        t.args[1],
                        rows.success("vec_new()")
                    ),
                );
            }
            d.emit(&mut fast, p, rows, &context, length.as_deref(), true);
            alternative = Some((method, fast));
        }
        d.emit(&mut prelude, p, rows, &context, length.as_deref(), false);
        (prelude, String::new(), "")
    } else if let Some(rows) = rows {
        let ty = rows.ty();
        let failure = rows.failure();
        let output = format!("{p}output");
        let success = rows.success(&output);
        let leaf = layout
            .links
            .iter()
            .map(|&j| {
                format!(
                    "(match {arg}.{} {{ Some(_) => false, None => true, }})",
                    layout.fields[j].0
                )
            })
            .collect::<Vec<_>>()
            .join(" && ");
        // Allocation failure cannot alias an actual packed state: even four
        // channels occupy only the low 32 bits. Never publish a partial walk.
        let wrong_leaf = gate.map_or_else(
            || "!= 1".to_owned(),
            |g| format!("> {}", g.above.max(g.below)),
        );
        let wrap = |reserve: &str| {
            format!(
                "let mut {output}: {ty} = vec_new();
            {reserve}
            let {p}state = {helper}(&{arg}, u64::MAX, &mut {output});
            if {p}state == u64::MAX {{return {failure};}}
            if {leaf} && {output}.len() {wrong_leaf} {{return {failure};}}
            {success}"
            )
        };
        if hint > 1 {
            // If reservation fails, the ordinary per-node growth still
            // decides whether the tree can be returned successfully.
            let reserve = format!("let {p}hint = vec_try_reserve(&mut {output}, {hint});");
            alternative = Some(("reserve-tree-output", wrap(&reserve)));
        }
        (wrap(""), format!(", output: &mut {ty}"), "uses alloc")
    } else {
        (step(arg, "u64::MAX", true), String::new(), "")
    };
    if omit_fold {
        return (body, count_helper, alternative);
    }
    let source = format!(
        "fn {helper}(node: &{}, remaining:u64{param}) -> {packed_ty}
        {effect} decreases remaining
        {{ if remaining == 0 {{return 0{packed_ty};}} {recursive} }}",
        record.name.name
    );
    (body, source + &count_helper, alternative)
}

#[test]
fn hidden_liveness_follows_cross_channel_paths() {
    let mut model = MultiNetwork {
        payload: vec![vec![1]; 4],
        bias: vec![0; 4],
        children: vec![vec![vec![0; 4]; 4]; 2],
        readout: vec![vec![1, 0, 0, 0], vec![0, 0, 0, 0]],
        output_bias: vec![0, 0],
    };
    model.children[0][1][2] = 1;
    model.children[1][0][1] = -1;
    model.children[1][3][3] = 1;
    assert_eq!(live_channels(&model), [true, true, true, false]);
    model.readout[1][3] = 1;
    assert_eq!(live_channels(&model), [true; 4]);
}
