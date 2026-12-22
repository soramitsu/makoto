//! Distinguish a rooted vector from one vector per vertex by the presence
//! of a root argument. Padding belongs to the ABI, never to the training set.
use super::super::{
    hidden_emit,
    rows::{self, Rows},
    sequence::{End, Readout},
};
use super::*;
use makoto_core::{TypeDef, TypeId};
use makoto_learn::hidden_graph::{self, Graph, Scope, MAX_OUTPUTS, MAX_WIDTH};

#[derive(Clone, Copy)]
pub(super) struct Layout {
    pub(super) capacity: Option<usize>,
    pub(super) width: usize,
    pub(super) record: Option<TypeId>,
    pub(super) rows: Option<Rows>,
}
impl Layout {
    pub(super) fn read(p: &Program, ty: &Ty, rooted: bool, module: &str) -> Option<Self> {
        if !rooted {
            if let Some(rows) = Rows::read(p, ty) {
                return Some(Self {
                    capacity: None,
                    width: rows.width,
                    record: None,
                    rows: Some(rows),
                });
            }
        }
        let bytes = |ty: &Ty| match ty {
            Ty::Array(t, n) if **t == Ty::Int(IntTy::U8) => Some(*n as usize),
            _ => None,
        };
        let (capacity, width, record) = if let Ty::Struct(id) = ty {
            let TypeDef::Struct(r) = p.ty(*id) else {
                return None;
            };
            if r.name.module != module || !r.copy || r.linear || r.origin.is_some() {
                return None;
            }
            let count = if rooted {
                None
            } else {
                Some(bytes(&r.fields.first()?.ty)?)
            };
            for f in &r.fields {
                if count.map_or(f.ty != Ty::Int(IntTy::U8), |n| bytes(&f.ty) != Some(n)) {
                    return None;
                }
            }
            (count, r.fields.len(), Some(*id))
        } else if rooted {
            (None, bytes(ty)?, None)
        } else {
            (Some(bytes(ty)?), 1, None)
        };
        ((1..=MAX_OUTPUTS).contains(&width) && capacity.is_none_or(|n| (1..=4096).contains(&n)))
            .then_some(Self {
                capacity,
                width,
                record,
                rows: None,
            })
    }
    pub(super) fn node_limit(self) -> Option<usize> {
        self.capacity.or(self.rows.map(|_| 4096))
    }
    pub(super) fn tree(p: &Program, f: &makoto_core::Func) -> Option<Self> {
        Self::read(p, &f.ret, Rows::read(p, &f.ret).is_none(), &f.name.module)
    }
    pub(super) fn record(self, p: &Program) -> Option<(&str, Vec<&str>)> {
        let TypeDef::Struct(r) = p.ty(self.record?) else {
            return None;
        };
        Some((
            &r.name.name,
            r.fields.iter().map(|f| f.name.as_str()).collect(),
        ))
    }
    pub(super) fn batch_limit(self) -> usize {
        // Keep both expected arrays and the input storage within the fixture budget.
        (65536 / (self.node_limit().unwrap_or(1) * self.width)).min(64)
    }
    pub(super) fn values(self, args: &[Value]) -> usize {
        if self.rows.is_some() && matches!(&args[0], Value::Struct(..)) {
            let mut pending = vec![&args[0]];
            let mut n = 0;
            while let Some(Value::Struct(_, fields)) = pending.pop() {
                n += 1;
                for f in fields {
                    if let Value::Option(Some(x)) = f {
                        if let Value::Box(child) = x.as_ref() {
                            pending.push(child.as_ref());
                        }
                    }
                }
            }
            return n * self.width;
        }
        if self.node_limit().is_none() {
            return self.width;
        }
        let Value::Array(nodes) = &args[0] else {
            unreachable!("checked node slice")
        };
        nodes.len() * self.width
    }
    pub(super) fn flatten(
        self,
        value: &Value,
        args: &[Value],
        out: &mut Vec<i64>,
    ) -> Result<(), String> {
        if let Some(rows) = self.rows {
            return rows.flatten(value, self.values(args) / self.width, out);
        }
        let byte = |v: &Value| match v {
            Value::Int(y, IntTy::U8) => Ok(*y as i64),
            _ => Err("expected byte result"),
        };
        let fields = match (self.record, value) {
            (Some(id), Value::Struct(actual, fields))
                if id == *actual && fields.len() == self.width =>
            {
                fields.as_slice()
            }
            (None, Value::Array(xs)) if self.capacity.is_none() && xs.len() == self.width => {
                xs.as_slice()
            }
            (None, Value::Array(_)) if self.capacity.is_some() => std::slice::from_ref(value),
            _ => return Err("incorrect graph result shape".into()),
        };
        if let Some(cap) = self.capacity {
            let active = self.values(args) / self.width;
            let start = out.len();
            out.resize(start + active * self.width, 0);
            for (channel, field) in fields.iter().enumerate() {
                let Value::Array(xs) = field else {
                    return Err("expected array for each graph channel".into());
                };
                if xs.len() != cap || active > cap {
                    return Err("wrong graph channel length".into());
                }
                for (i, x) in xs.iter().enumerate() {
                    if i < active {
                        out[start + i * self.width + channel] = byte(x)?;
                    } else if byte(x)? != 0 {
                        return Err("unused per-node output rows must be zero".into());
                    }
                }
            }
        } else {
            for field in fields {
                out.push(byte(field)?);
            }
        }
        Ok(())
    }
}

pub(super) fn propose(
    t: &Training<'_>,
    fit: &mut Structured,
    graphs: &[Graph],
    nodes: usize,
    edges: usize,
    hops: usize,
    layout: Layout,
) -> Result<(), String> {
    let teacher = &t.program.func(t.teacher).name.name;
    let scope = if layout.node_limit().is_some() {
        Scope::Nodes
    } else {
        Scope::Root
    };
    let record = layout.record(t.program);
    let labels = if t.output_length != OutputLength::Aligned {
        fit.row_labels(layout.width)
    } else {
        let mut values = fit.labels.chunks_exact(layout.width);
        fit.arguments
            .iter()
            .map(|args| {
                values
                    .by_ref()
                    .take(layout.values(args) / layout.width)
                    .map(|row| row.iter().map(|&x| x as u8).collect())
                    .collect()
            })
            .collect::<Vec<_>>()
    };
    for width in 1..=MAX_WIDTH {
        if matches!(t.hidden,HiddenWidth::Fixed(w) if w!=width) {
            continue;
        }
        let mut candidates = vec![];
        let predict =
            |apply: &dyn Fn(usize, &Graph) -> Option<Vec<u8>>| -> Result<Vec<i64>, String> {
                let mut predictions = Vec::with_capacity(fit.labels.len());
                for (i, (g, expected)) in graphs.iter().zip(&labels).enumerate() {
                    let flat = apply(i, g).ok_or("invalid graph decoder")?;
                    if flat.len() != expected.len() * layout.width {
                        return Err("wrong predicted graph sequence length".into());
                    }
                    predictions.extend(flat.into_iter().map(i64::from));
                }
                Ok(predictions)
            };
        if let Some(id) = t.stop_predicate {
            let limits = fit.horizons();
            let arg = limits.as_ref().and_then(|_| t.args.last().copied());
            for (network, decoder, generated) in custom::fit(t.program, id, |callback| {
                makoto_learn::sequence::predicate::fit_graph_until(
                    graphs,
                    &labels,
                    nodes,
                    edges,
                    hops,
                    width,
                    layout.width,
                    limits.as_deref(),
                    callback,
                )
            })? {
                if generated.len() != labels.len()
                    || generated
                        .iter()
                        .zip(&labels)
                        .any(|(a, b)| a.len() != b.len() * layout.width)
                {
                    return Err("wrong predicted graph predicate length".into());
                }
                let predictions = generated.into_iter().flatten().map(i64::from).collect();
                candidates.push((
                    network,
                    None,
                    Some((decoder, End::Function(&t.program.func(id).name, arg))),
                    predictions,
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
                makoto_learn::sequence::function::fit_graph_generalizing
            } else {
                makoto_learn::sequence::function::fit_graph
            };
            for fitted in train(
                graphs,
                &labels,
                nodes,
                edges,
                hops,
                width,
                layout.width,
                limits.as_deref(),
            )? {
                let predictions =
                    predict(&|i, g| fitted.predict_flat(g, limits.as_ref().map(|s| s[i])))?;
                candidates.push((
                    fitted.network,
                    None,
                    Some((fitted.decoder, End::Learned(fitted.function, arg, symbolic))),
                    predictions,
                ));
            }
        } else if fit.output_length == OutputLength::Predicate {
            let limits = fit.horizons();
            let arg = limits.as_ref().and_then(|_| t.args.last().copied());
            for fitted in makoto_learn::sequence::predicate::fit_graph(
                graphs,
                &labels,
                nodes,
                edges,
                hops,
                width,
                layout.width,
                limits.as_deref(),
            )? {
                let predictions =
                    predict(&|i, g| fitted.predict_flat(g, limits.as_ref().map(|s| s[i])))?;
                candidates.push((
                    fitted.network,
                    None,
                    Some((fitted.decoder, End::Predicate(fitted.predicate, arg))),
                    predictions,
                ));
            }
        } else if fit.output_length == OutputLength::Stop {
            let limits = fit.horizons();
            let arg = limits.as_ref().and_then(|_| t.args.last().copied());
            for fitted in makoto_learn::sequence::stop::fit_graph(
                graphs,
                &labels,
                nodes,
                edges,
                hops,
                width,
                layout.width,
                limits.as_deref(),
            )? {
                let predictions =
                    predict(&|i, g| fitted.predict_flat(g, limits.as_ref().map(|s| s[i])))?;
                candidates.push((
                    fitted.network,
                    None,
                    Some((fitted.decoder, End::Stop(fitted.stop, arg))),
                    predictions,
                ));
            }
        } else if fit.output_length == OutputLength::Stream {
            let horizons = fit.horizons();
            for fitted in makoto_learn::sequence::stream::fit_graph(
                graphs,
                &labels,
                nodes,
                edges,
                hops,
                width,
                layout.width,
                horizons.as_deref(),
            )? {
                let predictions =
                    predict(&|i, g| fitted.predict_flat(g, horizons.as_ref().map(|s| s[i])))?;
                candidates.push((
                    fitted.network,
                    None,
                    Some((fitted.decoder, End::Count(fitted.count))),
                    predictions,
                ));
            }
        } else if fit.output_length == OutputLength::Sequence {
            for fitted in makoto_learn::sequence::fit_graph(
                graphs,
                &labels,
                nodes,
                edges,
                hops,
                width,
                layout.width,
            )? {
                let predictions = predict(&|_, g| fitted.predict_flat(g))?;
                candidates.push((
                    fitted.network,
                    None,
                    Some((fitted.decoder, End::Byte)),
                    predictions,
                ));
            }
        } else if t.output_length == OutputLength::Learned {
            for fitted in makoto_learn::length::fit_graph(
                graphs,
                &labels,
                nodes,
                edges,
                hops,
                width,
                layout.width,
            )? {
                let mut predictions = Vec::with_capacity(fit.labels.len());
                for (g, expected) in graphs.iter().zip(&labels) {
                    let flat = fitted
                        .predict_flat(g)
                        .ok_or("invalid graph emission model")?;
                    if flat.len() != expected.len() * layout.width {
                        return Err("wrong predicted graph length".into());
                    }
                    predictions.extend(flat.into_iter().map(i64::from));
                }
                candidates.push((fitted.network, Some(fitted.gate), None, predictions));
            }
        } else {
            for model in hidden_graph::fit_multi(graphs, &labels, nodes, edges, hops, width, scope)?
            {
                let mut predictions = Vec::with_capacity(fit.labels.len());
                for g in graphs {
                    let output = model
                        .predict(g, scope)
                        .ok_or("invalid graph output model")?;
                    predictions.extend(output.into_iter().flatten().map(i64::from));
                }
                candidates.push((model, None, None, predictions));
            }
        }
        for (model, gate, decoder, predictions) in candidates {
            let layers = model
                .layers
                .iter()
                .map(|l| json!({"own":l.own,"incoming":l.incoming,"bias":l.bias}))
                .collect::<Vec<_>>();
            let mut params = json!({
                "architecture":if t.structure==Structure::Auto{"auto"}else{"gnn"},
                "family":"gnn","encoder":"hidden-graph","hidden_width":width,"hops":layers.len(),"max_hops":hops,
                "layers":layers,"node_channels":nodes,"edge_channels":edges,
                "node_weights":model.node_weights,"edge_weights":model.edge_weights,
                "output_scope":if scope==Scope::Root{"root"}else{"nodes"},
                "output_channels":layout.width,"output_fields":record.as_ref().map(|r|&r.1),"node_capacity":layout.capacity,"variable_length":layout.rows.is_some(),
                "readout":{"weights":model.readout,"bias":model.bias},
                "training_rows":graphs.len(),"aggregation":"incoming_sum","activation":"clamp_u8"
            });
            if let Some(gate) = gate {
                rows::record_gate(&mut params, gate);
            }
            let decoder = decoder.as_ref().map(|(decoder, end)| Readout {
                decoder,
                end: end.read(),
            });
            if let Some(d) = decoder {
                d.record(&mut params, "clipped-sum");
            }
            let (code, alternative) = if let Some(rows) = layout.rows {
                hidden_emit::emit_rows(
                    &model,
                    &t.args,
                    &t.prefix,
                    teacher,
                    hidden_emit::VectorOutput {
                        rows,
                        gate,
                        decoder,
                        all_inputs: t.all_inputs,
                    },
                )?
            } else {
                hidden_emit::emit_multi(
                    &model,
                    &t.args,
                    &t.prefix,
                    teacher,
                    layout.capacity,
                    record.as_ref(),
                )?
            };
            fit.propose(
                params,
                width * layers.len(),
                predictions,
                code,
                None,
                alternative,
            )?;
        }
        if t.hidden == HiddenWidth::Adaptive && !fit.models.is_empty() {
            break;
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn bytes(xs: &[u8]) -> Value {
        Value::Array(
            xs.iter()
                .map(|&x| Value::int(x.into(), IntTy::U8))
                .collect(),
        )
    }

    #[test]
    fn only_active_vertices_become_training_rows() {
        let id = TypeId(0);
        let layout = Layout {
            capacity: Some(3),
            width: 2,
            record: Some(id),
            rows: None,
        };
        let args = [bytes(&[4, 5])];
        let labels = |ys: &[u8]| Value::Struct(id, vec![bytes(&[12, 33, 0]), bytes(ys)]);
        let mut out = vec![7, 8];
        layout
            .flatten(&labels(&[9, 22, 0]), &args, &mut out)
            .unwrap();
        assert_eq!(out, [7, 8, 12, 9, 33, 22]);
        for bad in [&[9, 22, 4][..], &[9, 22], &[9, 22, 0, 0]] {
            assert!(layout.flatten(&labels(bad), &args, &mut vec![]).is_err());
        }
    }

    #[test]
    fn rooted_records_keep_field_order_and_type_identity() {
        let id = TypeId(1);
        let layout = Layout {
            capacity: None,
            width: 2,
            record: Some(id),
            rows: None,
        };
        let value = |ty| {
            Value::Struct(
                ty,
                vec![Value::int(10, IntTy::U8), Value::int(3, IntTy::U8)],
            )
        };
        let mut out = vec![];
        layout.flatten(&value(id), &[], &mut out).unwrap();
        assert_eq!(out, [10, 3]);
        assert!(layout.flatten(&value(TypeId(2)), &[], &mut out).is_err());
        assert!(layout.flatten(&bytes(&[10, 3]), &[], &mut out).is_err());
    }
}
