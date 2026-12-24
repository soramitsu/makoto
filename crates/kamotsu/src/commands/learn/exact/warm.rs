//! Exact observations for a warm start. Each argument occupies one coordinate,
//! including U256. Split it into words only at the Core call boundary.
mod seeds;

use super::super::options::{Options, Sampling, Task};
use super::super::warm_start::{selection_rows, Selection};
use super::explore::{self, Oracle, Row};
use super::layout::{axis, wide, Layout};
use super::{data, Axis, BigInt, FnId, Json, Program, QName, Ty};
use makoto_core::{IntTy, TypeDef};
use makoto_interp::Value;
use makoto_learn::{exact::Sampler, geometry, Architecture};
use seeds::Seed;
use serde_json::json;
use std::collections::BTreeSet;

pub(in crate::commands::learn) struct Wide {
    domain: Domain,
    rows: Vec<Row>,
    labels: Row,
    steps: Vec<u64>,
    sampling: &'static str,
    probes: Option<Json>,
    seeds: Vec<Seed>,
}

struct Domain {
    layout: Layout,
    inputs: Vec<Ty>,
    output: Ty,
}

fn words(n: &BigInt) -> Row {
    vec![n >> 128, n & BigInt::from(u128::MAX)]
}

fn number(mut row: Row) -> BigInt {
    let lo = row.pop().expect("integer output");
    match row.pop() {
        Some(hi) => (hi << 128) + lo,
        None => lo,
    }
}

fn scalar_type(ty: &Ty) -> Ty {
    if matches!(ty, Ty::Struct(_)) {
        Ty::BigUint
    } else {
        ty.clone()
    }
}

fn domain_axis(ty: &Ty) -> Axis {
    let mut bounds = axis(&scalar_type(ty));
    if matches!(ty, Ty::Struct(_)) {
        bounds.max = Some((BigInt::from(1) << 256) - 1u8);
    }
    bounds
}

impl Domain {
    fn flatten(&self, x: &[BigInt]) -> Row {
        let mut row = Vec::with_capacity(self.layout.inputs.len());
        for (ty, value) in self.inputs.iter().zip(x) {
            if matches!(ty, Ty::Struct(_)) {
                row.extend(words(value));
            } else {
                row.push(value.clone());
            }
        }
        row
    }

    fn pool(
        &self,
        p: &Program,
        id: FnId,
        sampling: &Sampling,
    ) -> Result<(Vec<Row>, &'static str), String> {
        let axes: Vec<_> = self.inputs.iter().map(domain_axis).collect();
        match sampling {
            Sampling::Provided(path) => {
                let types: Vec<_> = self.inputs.iter().map(scalar_type).collect();
                let rows = data::rows(path, &types)?;
                for (i, row) in rows.iter().enumerate() {
                    for (j, (n, axis)) in row.iter().zip(&axes).enumerate() {
                        if !axis.contains(n) {
                            return Err(format!(
                                "input row {i}: coordinate {} is outside the range of U256",
                                j + 1
                            ));
                        }
                    }
                }
                Ok((rows, "provided"))
            }
            Sampling::Generated(count) => {
                let anchors = explore::constants(p, id);
                let bits = anchors.iter().map(BigInt::bits).max().unwrap_or(0) + 64;
                let mut sampler = Sampler::new(&axes, &anchors, bits.max(1024), 0);
                let mut rows = BTreeSet::new();
                // A wide result may still have a small finite input domain.
                let size = axes.iter().try_fold(1usize, |n, a| {
                    n.checked_mul(usize::try_from(a.len()?).ok()?)
                });
                let wanted = size.map_or(*count, |n| n.min(*count));
                if size == Some(wanted) {
                    for i in 0..wanted {
                        let mut index = i;
                        rows.insert(
                            axes.iter()
                                .map(|a| {
                                    let len = usize::try_from(a.len().unwrap()).unwrap();
                                    let value = a.min.as_ref().unwrap() + index % len;
                                    index /= len;
                                    value
                                })
                                .collect(),
                        );
                    }
                    return Ok((rows.into_iter().collect(), "exhaustive"));
                }
                for row in sampler
                    .corners()
                    .into_iter()
                    .chain((0..wanted * 16).map(|_| sampler.row()))
                {
                    rows.insert(row);
                    if rows.len() == wanted {
                        break;
                    }
                }
                Ok((rows.into_iter().collect(), "generated"))
            }
            Sampling::Exhaustive => Err("wide warm starts need --samples or --inputs".into()),
        }
    }

    fn observe(&self, oracle: &mut Oracle, x: &[BigInt]) -> Result<(BigInt, u64), String> {
        let start = oracle.usage.steps;
        let y = oracle
            .label(&self.flatten(x))?
            .ok_or("unexpected precondition")?;
        Ok((number(y), oracle.usage.steps - start))
    }
}

// Geometry only decides which calls to make. Use ranks for its input axes
// so adjacent 256-bit values remain distinct, and signed bit lengths as
// feedback. Fitting and scoring always use the original integers.
fn ranks(rows: &[Row]) -> Vec<Vec<i64>> {
    let mut indices: Vec<_> = (0..rows.len()).collect();
    let mut result = vec![vec![0; rows[0].len()]; rows.len()];
    for j in 0..rows[0].len() {
        indices.sort_unstable_by_key(|&i| &rows[i][j]);
        let mut rank = 0;
        for (k, &i) in indices.iter().enumerate() {
            if k > 0 && rows[i][j] != rows[indices[k - 1]][j] {
                rank = k as i64;
            }
            result[i][j] = rank;
        }
    }
    result
}

impl Wide {
    pub fn applies(p: &Program, id: FnId) -> Result<bool, String> {
        let f = p.func(id);
        let mut needed = false;
        for ty in f
            .params
            .iter()
            .map(|a| &f.locals[a.local.index()].ty)
            .chain([&f.ret])
        {
            if let Ty::Struct(id) = ty {
                let TypeDef::Struct(s) = p.ty(*id) else {
                    unreachable!()
                };
                if s.name != QName::new("uint", "U256")
                    || s.fields.len() != 2
                    || s.fields
                        .iter()
                        .zip(["hi", "lo"])
                        .any(|(f, name)| f.name != name || f.ty != Ty::Int(IntTy::U128))
                {
                    return Err("warm start expects std::uint::U256 for 256-bit integers".into());
                }
                needed = true;
            } else if !ty.is_big() && !matches!(ty, Ty::Int(_)) {
                return Err("warm start requires by-value integer arguments and result".into());
            } else {
                needed |= wide(ty);
            }
        }
        Ok(needed)
    }

    pub fn train(
        p: &Program,
        id: FnId,
        source: &str,
        helper: &str,
        supports_big: bool,
        options: &Options,
    ) -> Result<(Self, Vec<usize>), String> {
        let Task::Approx {
            sampling,
            probes,
            architecture,
            ..
        } = &options.task
        else {
            return Err("warm start requires numeric fitting".into());
        };
        let family = architecture.unwrap_or(Architecture::Auto);
        if !matches!(
            family,
            Architecture::Auto | Architecture::Constant | Architecture::Affine
        ) {
            return Err("wide warm starts support --architecture auto, affine or constant".into());
        }
        let f = p.func(id);
        if f.params.len() > makoto_learn::exact::MAX_INPUTS {
            return Err("wide warm starts support up to 16 parameters".into());
        }
        let domain = Domain {
            layout: Layout::new(p, id, (32, 2))?,
            inputs: f
                .params
                .iter()
                .map(|a| f.locals[a.local.index()].ty.clone())
                .collect(),
            output: f.ret.clone(),
        };
        let (pool, sampling) = domain.pool(p, id, sampling)?;
        let mut rows = Vec::new();
        let mut labels = Vec::new();
        let mut steps = Vec::new();
        let probes = explore::drive(p, &f.name, id, &domain.layout, |oracle| {
            let mut measure = |i: usize| -> Result<_, String> {
                let (n, cost) = domain.observe(oracle, &pool[i])?;
                let scale = if n.sign() == num_bigint::Sign::Minus {
                    -1
                } else {
                    1
                } * n.bits() as i64;
                rows.push(pool[i].clone());
                labels.push(n);
                steps.push(cost);
                Ok(vec![scale])
            };
            if let Some(budget) = *probes {
                let trace = geometry::probe(&ranks(&pool), budget, measure)?;
                Ok(Some(
                    json!({"policy":"rank-geometry-v1", "pool_size":pool.len(),
                    "pool_sampling":sampling, "indices":trace.indices}),
                ))
            } else {
                for i in 0..pool.len() {
                    measure(i)?;
                }
                Ok(None)
            }
        })?;
        let selection = selection_rows(rows.len())?;
        let (xs, ys): (Vec<_>, Vec<_>) = rows
            .iter()
            .zip(&labels)
            .enumerate()
            .filter(|(i, _)| selection.binary_search(i).is_err())
            .map(|(_, (x, y))| (x.clone(), y.clone()))
            .unzip();
        let emit = seeds::Source::new(&domain, source, &f.name.name, helper, supports_big)?;
        let seeds = emit.fit(&xs, &ys, family, options.warm_error.as_ref())?;
        let sampling = if probes.is_some() {
            "adaptive"
        } else {
            sampling
        };
        Ok((
            Self {
                domain,
                rows,
                labels,
                steps,
                sampling,
                probes,
                seeds,
            },
            selection,
        ))
    }

    pub fn len(&self) -> usize {
        self.seeds.len()
    }

    pub fn body(&self, rank: usize) -> String {
        self.seeds[rank].body.clone()
    }

    pub fn model(&self, rank: usize) -> Json {
        self.seeds[rank].description()
    }

    pub fn arguments(&self, i: usize) -> Vec<Value> {
        self.domain
            .layout
            .arguments(&self.domain.flatten(&self.rows[i]))
    }

    pub fn result(&self, i: usize) -> Value {
        let y = &self.labels[i];
        if matches!(self.domain.output, Ty::Struct(_)) {
            self.domain.layout.result_value(&words(y))
        } else {
            self.domain.layout.result_value(std::slice::from_ref(y))
        }
    }

    pub fn validate(
        &self,
        p: &Program,
        predictor: FnId,
        target: FnId,
        rank: usize,
        selection: &[usize],
    ) -> Result<(Json, Vec<Selection>), String> {
        let seed = &self.seeds[rank];
        let layout = &self.domain.layout;
        let cost = explore::drive(p, &p.func(predictor).name, predictor, layout, |oracle| {
            for (i, x) in self.rows.iter().enumerate() {
                let (n, _) = self.domain.observe(oracle, x)?;
                if n != seed.predict(x) {
                    return Err(format!("emitted wide seed disagrees with model on row {i}"));
                }
            }
            Ok(oracle.usage.steps)
        })?;
        let rows = explore::drive(p, &p.func(target).name, target, layout, |oracle| {
            let mut rows = Vec::new();
            for (i, x) in self.rows.iter().enumerate() {
                let (n, after) = self.domain.observe(oracle, x)?;
                if selection.binary_search(&i).is_ok() {
                    rows.push(Selection {
                        input: json!(x.iter().map(ToString::to_string).collect::<Vec<_>>()),
                        teacher: json!(self.labels[i].to_string()),
                        result: json!(n.to_string()),
                        before: self.steps[i],
                        after,
                    });
                }
            }
            Ok(rows)
        })?;
        let score = &seed.score;
        let report = json!({
            "inputs":self.rows.len(), "sampling":self.sampling, "probes":self.probes,
            "seed":{"inputs":self.rows.len() - selection.len(), "exact":score.exact,
                "max_error":score.max_error.to_string(), "total_error":score.total_error.to_string(),
                "replay_steps":cost}
        });
        Ok((report, rows))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn uint_is_bounded_and_rejoins_both_words() {
        let ty = Ty::Struct(makoto_core::TypeId(0));
        let axis = domain_axis(&ty);
        assert!(!axis.contains(&BigInt::from(-1)));
        assert!(!axis.contains(&(BigInt::from(1) << 256usize)));
        for n in [
            BigInt::from(0),
            BigInt::from(u128::MAX),
            BigInt::from(1) << 128usize,
            (BigInt::from(1) << 256usize) - 1u8,
        ] {
            assert!(axis.contains(&n));
            assert_eq!(number(words(&n)), n);
        }
    }
}
