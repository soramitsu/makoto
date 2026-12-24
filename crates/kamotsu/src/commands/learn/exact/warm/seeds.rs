//! Fit on training rows only. Include inexpensive affine projections even
//! when the smallest-error fit requires a costly multiply or division.
use super::super::{describe_model, emit, Emitter, Family, Formula, Layout, Model, Signature};
use super::{domain_axis, scalar_type, words, Architecture, BigInt, Domain, Json, Row, Ty};
use makoto_learn::exact::{score, search, Config, Cut, Range, Score};
use serde_json::json;
use std::collections::BTreeSet;

pub(super) struct Seed {
    family: Family,
    model: Model,
    range: Range,
    pub body: String,
    pub score: Score,
}

impl Seed {
    pub fn predict(&self, x: &[BigInt]) -> BigInt {
        self.range.clamp(self.model.predict(x))
    }

    pub fn description(&self) -> Json {
        json!({"family":self.family.name(), "model":describe_model(&self.model),
            "min":self.range.min.as_ref().map(ToString::to_string),
            "max":self.range.max.as_ref().map(ToString::to_string)})
    }
}

pub(super) struct Source<'a> {
    domain: &'a Domain,
    signature: Signature,
    helper: &'a str,
    taken: BTreeSet<String>,
    supports_big: bool,
    range: Range,
}

fn term(n: usize, i: usize, coefficient: i8) -> (Vec<u8>, BigInt) {
    let mut powers = vec![0; n];
    powers[i] = 1;
    (powers, coefficient.into())
}

fn projection(n: usize, i: usize) -> Formula {
    Formula {
        terms: vec![term(n, i, 1)],
        ..Formula::constant(0.into())
    }
}

impl<'a> Source<'a> {
    pub fn new(
        domain: &'a Domain,
        source: &str,
        teacher: &str,
        helper: &'a str,
        supports_big: bool,
    ) -> Result<Self, String> {
        let axis = domain_axis(&domain.output);
        Ok(Self {
            domain,
            signature: Signature::of(source, teacher)?,
            helper,
            taken: emit::names(&[source]),
            supports_big,
            range: Range {
                min: axis.min,
                max: axis.max,
            },
        })
    }

    // Widen unsigned arguments once at the expression sites. This also
    // handles a u64 search with a smaller threshold in a 0.1 package.
    fn direct_input(&self, i: usize) -> Option<String> {
        let name = &self.signature.names[i];
        match (&self.domain.inputs[i], &self.domain.output) {
            (a, b) if a == b => Some(name.clone()),
            (Ty::Int(a), Ty::Int(b)) if !a.signed() && !b.signed() && a.bits() <= b.bits() => {
                Some(format!("({name} as {})", b.name()))
            }
            _ => None,
        }
    }

    pub fn fit(
        &self,
        rows: &[Row],
        labels: &[BigInt],
        architecture: Architecture,
        limit: Option<&BigInt>,
    ) -> Result<Vec<Seed>, String> {
        let n = self.domain.inputs.len();
        let mut seeds = Vec::<Seed>::new();
        let mut add = |family, model: Model, body: String| {
            if seeds.iter().any(|s| s.model == model) {
                return;
            }
            let score = score(&model, &self.range, rows, labels);
            if limit.is_some_and(|max| &score.max_error > max) {
                return;
            }
            seeds.push(Seed {
                family,
                model,
                body,
                range: self.range.clone(),
                score,
            });
        };

        if architecture != Architecture::Affine {
            let low = labels.iter().min().unwrap();
            let high = labels.iter().max().unwrap();
            let middle = low + (high - low) / 2u8;
            let expr = if matches!(self.domain.output, Ty::Struct(_)) {
                let limbs = words(&middle);
                format!(
                    "{} {{ hi: {}, lo: {} }}",
                    self.signature.result, limbs[0], limbs[1]
                )
            } else {
                middle.to_string()
            };
            add(
                Family::Constant,
                Model::Leaf(Formula::constant(middle)),
                format!("{{ {expr} }}"),
            );
        }
        if architecture != Architecture::Constant {
            let inputs: Vec<_> = (0..n).map(|i| self.direct_input(i)).collect();
            for (i, expr) in inputs.iter().enumerate() {
                let Some(name) = expr else { continue };
                add(
                    Family::Affine,
                    Model::Leaf(projection(n, i)),
                    format!("{{ {name} }}"),
                );
            }
            // A clamped difference is a common seed for residual thresholds.
            // Emit it directly even on the 0.1 profile without BigInt.
            if let [Some(a), Some(b)] = inputs.as_slice() {
                let names = [a, b];
                if self.range.min == Some(0.into()) && !matches!(self.domain.output, Ty::Struct(_))
                {
                    for (i, j) in [(0, 1), (1, 0)] {
                        let mut f = projection(n, i);
                        f.terms.push(term(n, j, -1));
                        let (a, b) = (names[i], names[j]);
                        add(
                            Family::Affine,
                            Model::Leaf(f),
                            format!("{{ if {a} > {b} {{ {a} - {b} }} else {{ 0 }} }}"),
                        );
                    }
                }
                // Two ordered inputs often delimit a search interval. A
                // single exact comparison can choose the appropriate end.
                let distances = || rows.iter().map(|x| &x[0] - &x[1]);
                if let (Architecture::Auto, Some(low), Some(high)) = (
                    architecture,
                    distances()
                        .filter(|d| d.sign() == num_bigint::Sign::Minus)
                        .max(),
                    distances()
                        .filter(|d| d.sign() != num_bigint::Sign::Minus)
                        .min(),
                ) {
                    let less = if matches!(self.domain.output, Ty::Struct(_)) {
                        format!("{a}.hi < {b}.hi || ({a}.hi == {b}.hi && {a}.lo < {b}.lo)")
                    } else {
                        format!("{a} < {b}")
                    };
                    for (i, j) in [(0, 1), (1, 0)] {
                        let cut = Cut {
                            weights: vec![1.into(), (-1).into()],
                            limit: 0.into(),
                            gap: (low.clone(), high.clone()),
                        };
                        let model = Model::Split {
                            cut,
                            below: Box::new(Model::Leaf(projection(n, i))),
                            above: Box::new(Model::Leaf(projection(n, j))),
                        };
                        add(
                            Family::Piecewise,
                            model,
                            format!("{{ if {less} {{ {} }} else {{ {} }} }}", names[i], names[j]),
                        );
                    }
                }
            }
            if self.supports_big {
                let config = Config {
                    max_error: limit.cloned().unwrap_or_default(),
                    family: Family::Affine,
                    accurate: true,
                    range: self.range.clone(),
                };
                for candidate in search(rows, labels, &config)?.candidates {
                    let body = self.emit(&candidate.model);
                    add(candidate.family, candidate.model, body);
                }
            }
        }
        if seeds.is_empty() {
            return Err("no wide seed met the training error budget for this architecture and language profile".into());
        }
        seeds.sort_by_cached_key(|s| {
            (
                s.score.total_error.clone(),
                s.score.max_error.clone(),
                s.body.len(),
            )
        });
        Ok(seeds)
    }

    // The existing exact emitter handles rational coefficients and clamps
    // machine outputs before narrowing. Convert U256 at the two boundaries.
    fn emit(&self, model: &Model) -> String {
        let inputs = self.domain.inputs.iter().map(scalar_type).collect();
        let layout = Layout::columns(inputs, scalar_type(&self.domain.output), 1);
        let mut emitter = Emitter::new(&layout, &self.signature, self.helper, self.taken.clone());
        let base = BigInt::from(1) << 128usize;
        for (path, ty) in emitter.paths.iter_mut().zip(&self.domain.inputs) {
            if matches!(ty, Ty::Struct(_)) {
                *path =
                    format!("(({path}.hi as BigUint) * {base}BigUint + ({path}.lo as BigUint))");
            }
        }
        let function = emitter.function(&[model]);
        let mut body = function.body;
        if matches!(self.domain.output, Ty::Struct(_)) {
            let result = &self.signature.result;
            let max = self.range.max.as_ref().unwrap();
            let mut name = String::from("predicted");
            while self.signature.names.contains(&name) {
                name.push('_');
            }
            let inner = body.replace('\n', "\n    ");
            body = format!("{{\n    let {name} = {inner};\n    if {name} > {max} {{\n        {result} {{ hi: u128::MAX, lo: u128::MAX }}\n    }} else {{\n        {result} {{ hi: ({name} / {base}) as u128, lo: ({name} % {base}) as u128 }}\n    }}\n}}");
        }
        body + &function.helpers
    }
}
