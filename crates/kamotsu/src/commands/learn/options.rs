use makoto_core::QName;
use makoto_learn::{
    induction::{Counterexamples, MAX_OPAQUE_QUERIES, QUERY_LIMIT},
    Architecture, Objective,
};
use std::path::PathBuf;

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(super) enum Order {
    #[default]
    Size,
    Learned,
    Adaptive,
}

impl Order {
    pub(super) fn name(self) -> &'static str {
        match self {
            Self::Size => "size",
            Self::Learned => "learned",
            Self::Adaptive => "adaptive",
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Structure {
    Auto,
    BitTree,
    Gnn,
    Fold,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum HiddenWidth {
    // Widen only if no smaller model meets the requested budget.
    Adaptive,
    Compare,
    Fixed(usize),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum OutputLength {
    Aligned,
    Learned,
    Sequence,
    Stream,
    Stop,
    Predicate,
    Function,
    Generalize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum BandPrior {
    Subunit([u8; 2]),
    Clipped,
}

#[derive(Debug, PartialEq)]
pub(super) enum Task {
    Approx {
        structure: Structure,
        output_length: OutputLength,
        stop_predicate: Option<QName>,
        all_inputs: bool,
        hops: Option<usize>,
        hidden: HiddenWidth,
        max_error: u32,
        architecture: Option<Architecture>,
        objective: Objective,
        sampling: Sampling,
        probes: Option<usize>,
        band_prior: Option<BandPrior>,
    },
    Lookup(PathBuf),
}

#[derive(Debug, PartialEq)]
pub(super) enum Sampling {
    Exhaustive,
    Generated(usize),
    Provided(PathBuf),
}

#[derive(Debug)]
pub(super) enum Source {
    Teacher(QName),
    Examples(PathBuf),
}

#[derive(Debug)]
pub struct Options {
    pub(super) source: Source,
    pub(super) target: QName,
    pub(super) implicit_target: bool,
    pub(super) task: Task,
    pub(super) discover: bool,
    pub(super) learn_representation: bool,
    pub(super) induce: bool,
    pub(super) ranking: Order,
    pub(super) counterexamples: Counterexamples,
    pub(super) probe_values: Option<PathBuf>,
    pub(super) probe_limit: usize,
    pub(super) learn_memory: bool,
    pub(super) warm_start: bool,
    // The fixed-width fitter uses Task::max_error. Wide seeds have no
    // implicit bound and an explicit limit may exceed a machine word.
    pub(super) warm_error: Option<num_bigint::BigInt>,
    pub(super) out: Option<PathBuf>,
    // None defers the default until the input representation is known.
    pub(super) native: Option<bool>,
    pub(super) equivalence: Option<PathBuf>,
}

pub(super) fn qualified(text: &str) -> Result<QName, String> {
    let ident = |s: &str| {
        !s.is_empty()
            && !s.as_bytes()[0].is_ascii_digit()
            && s.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
    };
    match text.split_once("::") {
        Some((m, f)) if ident(m) && ident(f) => Ok(QName::new(m, f)),
        _ => Err(format!("expected MODULE::FN, got `{text}`")),
    }
}

#[derive(Debug)]
pub(super) struct Minimize {
    pub item: QName,
    pub probes: usize,
    pub at_most: Option<num_bigint::BigInt>,
    pub inputs: Option<PathBuf>,
    pub bounds: Option<Vec<[serde_json::Value; 2]>>,
    pub guide: Option<QName>,
    pub save: Option<PathBuf>,
    pub resume: Option<PathBuf>,
}

// num-bigint also accepts underscores. Keep CLI coordinates and thresholds
// in the same signed decimal format as the fixed-width path.
pub(super) fn decimal(s: &str) -> Option<num_bigint::BigInt> {
    let digits = s.strip_prefix(['+', '-']).unwrap_or(s);
    if digits.is_empty() || !digits.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    s.parse().ok()
}

impl Minimize {
    /// Whether the search needs exact observations that can leave it.
    pub fn traced(&self) -> bool {
        self.guide.is_some() || self.save.is_some() || self.resume.is_some()
    }

    pub fn parse(args: &[String]) -> Result<Self, String> {
        let (mut item, mut probes, mut at_most, mut inputs) = (None, None, None, None);
        let mut minimize = false;
        let mut bounds = None;
        let (mut guide, mut save, mut resume) = (None, None, None);
        let mut it = args.iter().map(String::as_str);
        while let Some(flag) = it.next() {
            let mut value = || {
                it.next()
                    .filter(|v| !v.is_empty() && !v.starts_with("--"))
                    .ok_or_else(|| format!("expected a value after `{flag}`"))
            };
            match flag {
                "--minimize" if !minimize => minimize = true,
                "--item" if item.is_none() => item = Some(qualified(value()?)?),
                "--inputs" if inputs.is_none() && bounds.is_none() => {
                    inputs = Some(value()?.into())
                }
                "--bounds" if bounds.is_none() && inputs.is_none() => {
                    bounds = Some(
                        serde_json::from_str(value()?)
                            .map_err(|_| "--bounds expects a JSON array of [min, max] pairs")?,
                    );
                }
                "--probes" if probes.is_none() => {
                    probes = Some(
                        value()?
                            .parse::<usize>()
                            .ok()
                            .filter(|n| (1..=1024).contains(n))
                            .ok_or("--minimize --probes takes 1..=1024")?,
                    );
                }
                "--guide" if guide.is_none() => guide = Some(qualified(value()?)?),
                "--save" if save.is_none() => save = Some(value()?.into()),
                "--resume" if resume.is_none() => resume = Some(value()?.into()),
                "--at-most" if at_most.is_none() => {
                    let s = value()?;
                    at_most =
                        Some(decimal(s).ok_or("--at-most takes a Makoto integer in decimal")?);
                }
                _ => {
                    return Err(format!(
                        "unexpected or repeated minimization option `{flag}`"
                    ))
                }
            }
        }
        if !minimize {
            return Err("expected --minimize".into());
        }
        Ok(Self {
            item: item.ok_or("--minimize requires --item MODULE::FN")?,
            probes: probes.unwrap_or(64),
            at_most,
            inputs,
            bounds,
            guide,
            save,
            resume,
        })
    }
}

impl Options {
    pub fn parse(args: &[String]) -> Result<Self, String> {
        let mut item = None;
        let mut examples = None;
        let mut target = None;
        let mut keys = None;
        let mut limit = None;
        let mut architecture = None;
        let mut structure = Structure::Auto;
        let mut hops = None;
        let mut hidden = None;
        let mut sampling = None;
        let mut probes = None;
        let mut band_prior = None;
        let mut shift = None;
        let mut out = None;
        let mut optimize = None;
        let mut native = None;
        let mut output_length = None;
        let mut stop_predicate = None;
        let mut equivalence = None;
        let mut policy = None;
        let mut ranking = None;
        let mut counterexamples = None;
        let mut probe_values = None;
        let mut probe_limit = None;
        let mut warm_start = false;
        let mut warm_error = None;
        let mut it = args.iter().map(String::as_str);
        while let Some(flag) = it.next() {
            if flag == "--warm-start" {
                if warm_start {
                    return Err("repeated learn option `--warm-start`".into());
                }
                warm_start = true;
                continue;
            }
            if matches!(
                flag,
                "--discover" | "--learn-representation" | "--induce" | "--learn-memory"
            ) {
                if let Some(previous) = policy {
                    if previous == flag {
                        return Err(format!("repeated learn option `{flag}`"));
                    }
                    return Err(format!("choose only one of {previous} and {flag}"));
                }
                policy = Some(flag);
                continue;
            }
            let value = it
                .next()
                .filter(|v| !v.is_empty() && !v.starts_with("--"))
                .ok_or_else(|| format!("expected a value after `{flag}`"))?;
            match flag {
                "--item" if item.is_none() => item = Some(qualified(value)?),
                "--examples" if examples.is_none() => examples = Some(PathBuf::from(value)),
                "--as" if target.is_none() => target = Some(qualified(value)?),
                "--out" if out.is_none() => out = Some(value.into()),
                "--probe-values" if probe_values.is_none() => probe_values = Some(value.into()),
                "--probe-limit" if probe_limit.is_none() => {
                    probe_limit = Some(
                        value
                            .parse::<usize>()
                            .ok()
                            .filter(|n| (QUERY_LIMIT..=MAX_OPAQUE_QUERIES).contains(n))
                            .ok_or_else(|| {
                                format!("--probe-limit takes {QUERY_LIMIT}..={MAX_OPAQUE_QUERIES}")
                            })?,
                    )
                }
                "--ranking" if ranking.is_none() => {
                    ranking = Some(match value {
                        "size" => Order::Size,
                        "learned" => Order::Learned,
                        "adaptive" => Order::Adaptive,
                        _ => return Err("--ranking takes size, learned or adaptive".into()),
                    });
                }
                "--counterexamples" if counterexamples.is_none() => {
                    counterexamples =
                        Some(match value {
                            "off" => Counterexamples::Off,
                            "auto" => Counterexamples::Auto,
                            "opaque" => Counterexamples::Opaque,
                            "bit" => Counterexamples::Bit,
                            "feedback" => Counterexamples::Feedback,
                            "guided" => Counterexamples::Guided,
                            "exhaustive" => Counterexamples::Exhaustive,
                            "boundary" => Counterexamples::Boundary,
                            _ => return Err(
                                "--counterexamples takes off, auto, opaque, bit, feedback, guided, exhaustive or boundary"
                                    .into(),
                            ),
                        });
                }
                "--max-error" if limit.is_none() && keys.is_none() => {
                    if args.iter().any(|arg| arg == "--warm-start") {
                        let n = decimal(value)
                            .filter(|n| n.sign() != num_bigint::Sign::Minus)
                            .ok_or("--max-error takes a nonnegative decimal integer")?;
                        limit = Some(u32::try_from(&n).unwrap_or(u32::MAX));
                        warm_error = Some(n);
                    } else {
                        limit = Some(
                            value
                                .parse::<u32>()
                                .map_err(|_| "--max-error takes a nonnegative u32")?,
                        );
                    }
                }
                "--keys" if keys.is_none() && limit.is_none() => keys = Some(PathBuf::from(value)),
                "--samples" if sampling.is_none() => {
                    let n = value
                        .parse::<usize>()
                        .ok()
                        .filter(|n| (2..=65536).contains(n))
                        .ok_or("--samples takes 2..=65536")?;
                    sampling = Some(Sampling::Generated(n));
                }
                "--inputs" if sampling.is_none() => {
                    sampling = Some(Sampling::Provided(value.into()))
                }
                "--probe-prior" if band_prior.is_none() => {
                    band_prior = Some(match value {
                        "subunit" => BandPrior::Subunit([0, 0]),
                        "clipped" => BandPrior::Clipped,
                        _ => return Err("--probe-prior takes subunit or clipped".into()),
                    });
                }
                "--probe-shift" if shift.is_none() => {
                    let reason = "--probe-shift takes two comma-separated offsets in 0..=255";
                    let (x, y) = value.split_once(',').ok_or(reason)?;
                    shift = Some([
                        x.parse::<u8>().map_err(|_| reason)?,
                        y.parse::<u8>().map_err(|_| reason)?,
                    ]);
                }
                "--probes" if probes.is_none() => {
                    use makoto_learn::radial::MAX_CLIPPED_PROBES as MAX_PROBES;
                    probes = Some(
                        value
                            .parse::<usize>()
                            .ok()
                            .filter(|n| (2..=MAX_PROBES).contains(n))
                            .ok_or_else(|| format!("--probes takes 2..={MAX_PROBES}"))?,
                    );
                }
                "--hops" if hops.is_none() => {
                    hops = Some(
                        value
                            .parse::<usize>()
                            .ok()
                            .filter(|x| (1..=makoto_learn::graph::MAX_HOPS).contains(x))
                            .ok_or_else(|| {
                                format!(
                                    "--hops takes a maximum depth of 1..={}",
                                    makoto_learn::graph::MAX_HOPS
                                )
                            })?,
                    );
                }
                "--hidden-width" if hidden.is_none() => {
                    use makoto_learn::hidden_graph::MAX_WIDTH;
                    hidden = Some(if value == "auto" {
                        HiddenWidth::Compare
                    } else {
                        let width = value
                            .parse::<usize>()
                            .ok()
                            .filter(|n| (1..=MAX_WIDTH).contains(n))
                            .ok_or_else(|| {
                                format!("--hidden-width takes auto or 1..={MAX_WIDTH}")
                            })?;
                        HiddenWidth::Fixed(width)
                    });
                }
                "--architecture" if architecture.is_none() && structure == Structure::Auto => {
                    use Architecture::*;
                    if value == "bit-tree" {
                        structure = Structure::BitTree;
                        continue;
                    }
                    if matches!(value, "gnn" | "fold") {
                        structure = if value == "gnn" {
                            Structure::Gnn
                        } else {
                            Structure::Fold
                        };
                        continue;
                    }
                    architecture = Some(
                        [Auto, Constant, Affine, Tree, ErrorTree, Boosted, Relu, Deep, Scale, Geometry, Conic, Radial]
                            .into_iter()
                            .find(|a| a.name() == value)
                            .ok_or(
                                "--architecture takes auto, constant, affine, tree, error-tree, boosted, relu, deep, scale, geometry, conic, radial, bit-tree, gnn or fold",
                            )?,
                    );
                }
                "--stop-predicate" if stop_predicate.is_none() => {
                    stop_predicate = Some(qualified(value)?)
                }
                "--output-length" if output_length.is_none() => {
                    output_length = Some(match value {
                        "learned" => OutputLength::Learned,
                        "sequence" => OutputLength::Sequence,
                        "stream" => OutputLength::Stream,
                        "stop" => OutputLength::Stop,
                        "predicate" => OutputLength::Predicate,
                        "function" => OutputLength::Function,
                        "generalize" => OutputLength::Generalize,
                        _ => return Err(
                            "--output-length takes learned, sequence, stream, stop, predicate, function or generalize"
                                .into(),
                        ),
                    });
                }
                "--prove-equivalent" if equivalence.is_none() => equivalence = Some(value.into()),
                "--selection" if native.is_none() => {
                    native = Some(match value {
                        "native" => true,
                        "static" => false,
                        _ => return Err("--selection takes native or static".into()),
                    });
                }
                "--optimize" if optimize.is_none() => {
                    optimize = Some(match value {
                        "accuracy" => Objective::Accuracy,
                        "latency" => Objective::Latency,
                        "size" => Objective::Size,
                        _ => return Err("--optimize takes latency, accuracy or size".into()),
                    });
                }
                "--keys" | "--max-error" => {
                    return Err("choose exactly one of --max-error and --keys".into())
                }
                _ => return Err(format!("unexpected or repeated learn option `{flag}`")),
            }
        }
        if counterexamples.is_some() && policy != Some("--induce") {
            return Err("--counterexamples requires --induce".into());
        }
        if probe_values.is_some() && counterexamples != Some(Counterexamples::Opaque) {
            return Err("--probe-values requires --induce --counterexamples opaque".into());
        }
        if probe_limit.is_some()
            && !matches!(
                counterexamples,
                Some(Counterexamples::Opaque | Counterexamples::Bit | Counterexamples::Feedback)
            )
        {
            return Err(
                "--probe-limit requires --induce --counterexamples opaque, bit or feedback".into(),
            );
        }
        if ranking.is_some() && policy != Some("--induce") {
            return Err("--ranking requires --induce".into());
        }
        if warm_start {
            if item.is_none()
                || examples.is_some()
                || keys.is_some()
                || policy.is_some()
                || structure != Structure::Auto
                || output_length.is_some()
                || hops.is_some()
                || hidden.is_some()
                || stop_predicate.is_some()
                || band_prior.is_some()
                || equivalence.is_some()
                || optimize.is_some_and(|o| o != Objective::Latency)
            {
                return Err(
                    "--warm-start requires a numeric --item and optimizes complete search latency"
                        .into(),
                );
            }
            // A seed may be arbitrarily far from the returned candidate.
            // The search itself must still meet the original contract.
            limit.get_or_insert(u32::MAX);
            sampling.get_or_insert(Sampling::Generated(256));
        }
        if let Some(offset) = shift {
            let Some(BandPrior::Subunit(ref mut position)) = band_prior else {
                return Err("--probe-shift requires --probe-prior subunit".into());
            };
            *position = offset;
        }
        if band_prior.is_some() && (probes.is_none() || architecture != Some(Architecture::Radial))
        {
            return Err("--probe-prior requires --architecture radial and --probes N".into());
        }
        let maximum = match band_prior {
            None => makoto_learn::geometry::MAX_PROBES,
            Some(BandPrior::Subunit(_)) => makoto_learn::radial::MAX_BAND_PROBES,
            Some(BandPrior::Clipped) => makoto_learn::radial::MAX_CLIPPED_PROBES,
        };
        if probes.is_some_and(|n| n > maximum) {
            return Err(format!("--probes takes 2..={maximum} for this sampler"));
        }
        let implicit_target = target.is_none();
        let (source, target) = match (item, examples) {
            (Some(name), None) => {
                let target = target
                    .unwrap_or_else(|| QName::new(&name.module, format!("{}_learned", name.name)));
                (Source::Teacher(name), target)
            }
            (None, Some(path)) => {
                if keys.is_some()
                    || sampling.is_some()
                    || probes.is_some()
                    || equivalence.is_some()
                    || policy.is_some()
                    || structure != Structure::Auto
                    || output_length.is_some()
                    || stop_predicate.is_some()
                    || hops.is_some()
                    || hidden.is_some()
                    || native == Some(true)
                {
                    return Err("--examples uses static numeric fitting without teacher queries, sampling, structured modes or equivalence checks".into());
                }
                native = Some(false);
                limit.get_or_insert(0);
                (
                    Source::Examples(path),
                    target.unwrap_or_else(|| QName::new("model", "predict")),
                )
            }
            _ => {
                return Err(
                    "learn requires exactly one of --item MODULE::FN and --examples FILE".into(),
                )
            }
        };
        let objective = optimize.unwrap_or(if policy.is_some() {
            Objective::Accuracy
        } else {
            Objective::Latency
        });
        let native = native.or_else(|| {
            (objective != Objective::Latency || structure == Structure::BitTree).then_some(false)
        });
        if stop_predicate.is_some() {
            if output_length.is_some_and(|mode| mode != OutputLength::Predicate) {
                return Err("--stop-predicate requires --output-length predicate".into());
            }
            output_length = Some(OutputLength::Predicate);
        }
        if let Some(mode) = policy {
            if architecture.is_some() || structure != Structure::Auto || optimize.is_some() {
                return Err(format!("{mode} excludes --architecture and --optimize"));
            }
        }
        if policy.is_some() || structure == Structure::BitTree {
            let mode = policy.unwrap_or("bit-tree");
            if !matches!(sampling, Some(Sampling::Generated(_))) || limit != Some(0) {
                return Err(format!("{mode} requires --samples N and --max-error 0"));
            }
            if native == Some(true)
                || output_length.is_some()
                || hops.is_some()
                || hidden.is_some()
                || probes.is_some()
            {
                return Err(format!(
                    "{mode} uses static selection without structured options or probes"
                ));
            }
        }
        if native == Some(true) && objective != Objective::Latency {
            return Err("--selection native requires the latency objective".into());
        }
        if (hops.is_some() || hidden.is_some())
            && ((structure == Structure::Fold && hops.is_some())
                || !matches!(architecture, None | Some(Architecture::Auto)))
        {
            return Err("--hops requires gnn or auto, --hidden-width also accepts fold".into());
        }
        if probes.is_some()
            && (keys.is_some()
                || structure != Structure::Auto
                || hops.is_some()
                || hidden.is_some())
        {
            return Err("--probes supports numeric models and fixed feature encoders only".into());
        }
        if output_length.is_some()
            && (probes.is_some()
                || keys.is_some()
                || !matches!(architecture, None | Some(Architecture::Auto)))
        {
            return Err("--output-length requires a graph or tree vector model".into());
        }
        if equivalence.is_some() && limit != Some(0) {
            return Err("--prove-equivalent requires --max-error 0".into());
        }
        let task = if let Some(path) = keys {
            if objective != Objective::Latency
                || architecture.is_some()
                || sampling.is_some()
                || structure != Structure::Auto
                || hops.is_some()
                || hidden.is_some()
            {
                return Err("--keys supports only guarded lookup and --optimize latency".into());
            }
            Task::Lookup(path)
        } else {
            Task::Approx {
                structure,
                output_length: output_length.unwrap_or(OutputLength::Aligned),
                stop_predicate,
                all_inputs: matches!(
                    equivalence.as_deref().and_then(std::path::Path::to_str),
                    Some("all" | "all-success")
                ),
                hops,
                hidden: hidden.unwrap_or(HiddenWidth::Adaptive),
                max_error: limit.ok_or("learn requires --max-error N or --keys FILE")?,
                architecture,
                objective,
                sampling: sampling.unwrap_or(Sampling::Exhaustive),
                probes,
                band_prior,
            }
        };
        Ok(Self {
            source,
            target,
            implicit_target,
            task,
            discover: policy == Some("--discover"),
            learn_representation: policy == Some("--learn-representation"),
            induce: policy == Some("--induce"),
            ranking: ranking.unwrap_or_default(),
            counterexamples: counterexamples.unwrap_or_default(),
            probe_values,
            probe_limit: probe_limit.unwrap_or(QUERY_LIMIT),
            learn_memory: policy == Some("--learn-memory"),
            warm_start,
            warm_error,
            native,
            equivalence,
            out,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn parse(flags: &str) -> Result<Options, String> {
        Options::parse(
            &flags
                .split_whitespace()
                .map(str::to_owned)
                .collect::<Vec<_>>(),
        )
    }

    #[test]
    fn warm_start_samples_automatically_and_keeps_a_separate_search_contract() {
        let defaults = parse("--warm-start --item x::y").unwrap();
        assert!(defaults.warm_start);
        assert_eq!(defaults.target, QName::new("x", "y_learned"));
        assert!(matches!(
            defaults.task,
            Task::Approx {
                sampling: Sampling::Generated(256),
                max_error: u32::MAX,
                ..
            }
        ));
        for flags in [
            "--warm-start",
            "--optimize size",
            "--optimize accuracy",
            "--keys keys.json",
            "--discover --samples 8 --max-error 0",
            "--prove-equivalent all --max-error 0",
            "--architecture bit-tree",
            "--output-length learned",
        ] {
            assert!(
                parse(&format!("--item x::y --warm-start {flags}")).is_err(),
                "{flags}"
            );
        }
        assert!(parse("--examples data.json --warm-start").is_err());
    }

    #[test]
    fn ranking_is_an_explicit_induction_option_only() {
        let args = "--item m::foo --as m::bar --samples 64 --max-error 0";
        let options = |flags| parse(&format!("{args} {flags}"));
        assert_eq!(options("--induce").unwrap().ranking, Order::Size);
        assert_eq!(
            options("--induce --ranking size").unwrap().ranking,
            Order::Size
        );
        assert_eq!(
            options("--ranking learned --induce").unwrap().ranking,
            Order::Learned
        );
        let adaptive = options("--counterexamples auto --induce --ranking adaptive").unwrap();
        assert_eq!(adaptive.ranking, Order::Adaptive);
        assert_eq!(adaptive.counterexamples, Counterexamples::Auto);
        assert_eq!(
            options("--induce --counterexamples opaque")
                .unwrap()
                .counterexamples,
            Counterexamples::Opaque
        );
        assert_eq!(
            options("--induce --counterexamples guided")
                .unwrap()
                .counterexamples,
            Counterexamples::Guided
        );
        assert_eq!(
            options("--induce").unwrap().counterexamples,
            Counterexamples::Off
        );
        for flags in [
            "--counterexamples auto",
            "--counterexamples bit",
            "--induce --counterexamples exhaustive --counterexamples off",
            "--induce --counterexamples small",
            "--discover --counterexamples boundary",
            "--induce --ranking",
            "--induce --ranking accuracy",
            "--induce --ranking size --ranking learned",
            "--ranking learned",
            "--discover --ranking size",
            "--learn-memory --ranking learned",
            "--architecture bit-tree --ranking learned",
        ] {
            assert!(options(flags).is_err(), "{flags}");
        }
    }

    #[test]
    fn probe_values_require_explicit_opaque_induction() {
        let parse_flags =
            |flags: &str| parse(&format!("--item m::foo --samples 64 --max-error 0 {flags}"));
        let flags = "--induce --counterexamples opaque";
        assert!(parse_flags(flags).unwrap().probe_values.is_none());
        let options = parse_flags(&format!("--probe-values values.json {flags}")).unwrap();
        assert_eq!(options.probe_values, Some(PathBuf::from("values.json")));
        for bad in [
            "--probe-values values.json",
            "--induce --probe-values values.json",
            "--counterexamples opaque --probe-values values.json",
            "--induce --counterexamples guided --probe-values values.json",
            "--induce --counterexamples bit --probe-values values.json",
            "--induce --counterexamples feedback --probe-values values.json",
            "--induce --counterexamples auto --probe-values values.json",
            "--induce --counterexamples opaque --probe-values",
            "--induce --counterexamples opaque --probe-values a --probe-values b",
        ] {
            assert!(parse_flags(bad).is_err(), "{bad}");
        }
    }

    #[test]
    fn probe_limits_are_bounded_and_require_opaque_or_feedback_induction() {
        let parse_flags =
            |flags: &str| parse(&format!("--item m::foo --samples 64 --max-error 0 {flags}"));
        let flags = "--induce --counterexamples opaque";
        assert_eq!(parse_flags(flags).unwrap().probe_limit, QUERY_LIMIT);
        for n in [QUERY_LIMIT, 100000, MAX_OPAQUE_QUERIES] {
            let options =
                parse_flags(&format!("--probe-limit {n} {flags} --probe-values a")).unwrap();
            assert_eq!(options.probe_limit, n);
            for mode in [Counterexamples::Bit, Counterexamples::Feedback] {
                let feedback = parse_flags(&format!(
                    "--induce --counterexamples {} --probe-limit {n}",
                    mode.name()
                ))
                .unwrap();
                assert_eq!(feedback.counterexamples, mode);
                assert_eq!(feedback.probe_limit, n);
            }
        }
        for bad in [
            "--probe-limit 131072",
            "--induce --probe-limit 65536",
            "--induce --counterexamples auto --probe-limit 65536",
            "--induce --counterexamples guided --probe-limit 131072",
            "--induce --counterexamples bit --probe-limit 131073",
            "--induce --counterexamples feedback --probe-limit 131073",
            "--induce --counterexamples opaque --probe-limit",
            "--induce --counterexamples opaque --probe-limit invalid",
            "--induce --counterexamples opaque --probe-limit 65535",
            "--induce --counterexamples opaque --probe-limit 131073",
            "--induce --counterexamples opaque --probe-limit 70000 --probe-limit 80000",
        ] {
            assert!(parse_flags(bad).is_err(), "{bad}");
        }
    }

    #[test]
    fn discovery_requires_exact_generated_observations_and_no_family() {
        for mode in [
            "--discover",
            "--learn-representation",
            "--induce",
            "--learn-memory",
        ] {
            let prefix = format!("--item m::foo --as m::bar {mode}");
            for flags in [
                "--max-error 0",
                "--max-error 0 --inputs rows.json",
                "--samples 32 --max-error 1",
                "--keys data",
            ] {
                assert!(
                    parse(&format!("{prefix} {flags}")).is_err(),
                    "{mode} {flags}"
                );
            }
            let valid = format!("{prefix} --samples 32 --max-error 0");
            for selection in ["", "--selection static"] {
                let options = parse(&format!("{valid} {selection}")).unwrap();
                assert_eq!(options.discover, mode == "--discover");
                assert_eq!(
                    options.learn_representation,
                    mode == "--learn-representation"
                );
                assert_eq!(options.induce, mode == "--induce");
                assert_eq!(options.learn_memory, mode == "--learn-memory");
                assert_eq!(options.native, Some(false));
                assert!(matches!(
                    options.task,
                    Task::Approx {
                        objective: Objective::Accuracy,
                        ..
                    }
                ));
            }
            for extra in [
                "--discover",
                "--learn-representation",
                "--induce",
                "--learn-memory",
                "--architecture auto",
                "--architecture bit-tree",
                "--architecture gnn",
                "--optimize latency",
                "--selection native",
                "--probes 8",
                "--hops 1",
                "--hidden-width auto",
                "--output-length stop",
                "--stop-predicate m::halt",
            ] {
                assert!(
                    parse(&format!("{valid} {extra}")).is_err(),
                    "{mode} {extra}"
                );
            }
        }
    }

    #[test]
    fn learned_function_arguments_are_unambiguous() {
        let prefix = "--item m::foo --as m::bar";
        for tail in [
            "",
            "--max-error -1",
            "--max-error 1 --selection native --optimize size",
            "--max-error 2 --selection bogus",
            "--max-error 1 --selection native --selection static",
            "--max-error 4294967296",
            "--max-error 1 --architecture bad",
            "--max-error 1 --hops 0",
            "--max-error 1 --prove-equivalent domain.json",
            "--max-error 0 --prove-equivalent a --prove-equivalent b",
            "--max-error 0 --output-length unknown",
            "--max-error 0 --stop-predicate halt",
            "--max-error 0 --stop-predicate m::halt --output-length stop",
            "--max-error 0 --stop-predicate m::halt --stop-predicate m::again",
            "--max-error 0 --output-length sequence --output-length learned",
            "--max-error 0 --output-length sequence --architecture affine",
            "--max-error 0 --output-length learned --output-length learned",
            "--max-error 0 --output-length learned --architecture affine",
            "--keys file --output-length learned",
            "--max-error 1 --hidden-width 0",
            "--max-error 1 --hidden-width 5",
            "--max-error 1 --hidden-width 2 --hidden-width auto",
            "--max-error 1 --architecture deep --hidden-width auto",
            "--keys file --hidden-width 2",
            "--max-error 1 --hops 9",
            "--max-error 1 --hops 2 --hops 3",
            "--max-error 1 --architecture fold --hops 1",
            "--max-error 1 --architecture gnn --architecture auto",
            "--keys file --architecture gnn",
            "--max-error 1 --samples 1",
            "--max-error 1 --samples 65537",
            "--max-error 1 --samples 64 --inputs file",
            "--max-error 1 --probes 1",
            "--max-error 1 --probes 257",
            "--max-error 1 --probe-prior subunit --probes 100",
            "--max-error 1 --architecture radial --probes 8 --probe-prior clipped --probe-shift 1,2",
            "--max-error 1 --architecture radial --probes 16385 --probe-prior clipped",
            "--max-error 1 --architecture radial --probes 8 --probe-prior bad",
            "--max-error 1 --architecture radial --probes 8 --probe-prior clipped --probe-prior subunit",
            "--max-error 1 --architecture radial --probe-prior subunit",
            "--max-error 1 --architecture radial --probes 8 --probe-shift 1,2",
            "--max-error 1 --architecture radial --probes 4097 --probe-prior subunit",
            "--max-error 1 --architecture radial --probes 8 --probe-prior subunit --probe-shift 256,1",
            "--max-error 1 --probes 8 --probes 8",
            "--max-error 1 --probes 8 --architecture gnn",
            "--max-error 1 --probes 8 --architecture fold",
            "--max-error 1 --probes 8 --hops 1",
            "--max-error 1 --probes 8 --hidden-width auto",
            "--keys data --probes 8",
            "--keys file --architecture affine",
            "--max-error 1 --keys data",
            "--keys data --keys other",
            "--keys data --out",
            "--keys data --as x::f",
            "--keys x --optimize size",
            "--keys x --foo y",
        ] {
            assert!(parse(&format!("{prefix} {tail}")).is_err(), "{tail}");
        }
        for bad in ["../m::x", "m::f::x", "m::", "m::7", "m::a.b", "x"] {
            assert!(parse(&format!("--item {bad} --as m::x --max-error 1")).is_err());
        }
        let wide = parse(&format!(
            "{prefix} --max-error 0 --architecture radial --probe-prior clipped --probes 16384"
        ))
        .unwrap();
        assert!(matches!(
            wide.task,
            Task::Approx {
                probes: Some(16384),
                band_prior: Some(BandPrior::Clipped),
                ..
            }
        ));
        let request = parse(&format!(
            "{prefix} --max-error 0 --probes 4096 --probe-shift 32,1 \
             --architecture radial --probe-prior subunit"
        ))
        .unwrap();
        assert!(matches!(
            request.task,
            Task::Approx {
                probes: Some(4096),
                band_prior: Some(BandPrior::Subunit([32, 1])),
                ..
            }
        ));
        let p = parse(&format!(
            "{prefix} --max-error 0 --out result --optimize latency"
        ))
        .unwrap();
        assert_eq!(
            p.task,
            Task::Approx {
                structure: Structure::Auto,
                output_length: OutputLength::Aligned,
                stop_predicate: None,
                all_inputs: false,
                hops: None,
                hidden: HiddenWidth::Adaptive,
                max_error: 0,
                architecture: None,
                objective: Objective::Latency,
                sampling: Sampling::Exhaustive,
                probes: None,
                band_prior: None,
            }
        );
        assert_eq!(p.out.unwrap(), PathBuf::from("result"));
        assert_eq!(
            parse(&format!("{prefix} --keys data")).unwrap().task,
            Task::Lookup("data".into())
        );
    }
}
