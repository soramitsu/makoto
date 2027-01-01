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
        let mut target = None;
        let mut keys = None;
        let mut limit = None;
        let mut architecture = None;
        let mut structure = Structure::Auto;
        let mut hops = None;
        let mut hidden = None;
        let mut sampling = None;
        let mut probes = None;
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
                "--probes" if probes.is_none() => {
                    probes = Some(
                        value
                            .parse::<usize>()
                            .ok()
                            .filter(|n| (2..).contains(n))
                            .ok_or("--probes takes 2..")?,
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
                        [Auto, Constant, Affine, Tree, ErrorTree, Boosted, Relu, Deep, Scale]
                            .into_iter()
                            .find(|a| a.name() == value)
                            .ok_or(
                                "--architecture takes auto, constant, affine, tree, error-tree, boosted, relu, deep, scale, bit-tree, gnn or fold",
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
                || keys.is_some()
                || policy.is_some()
                || structure != Structure::Auto
                || output_length.is_some()
                || hops.is_some()
                || hidden.is_some()
                || stop_predicate.is_some()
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
        let maximum = makoto_learn::geometry::MAX_PROBES;
        if probes.is_some_and(|n| n > maximum) {
            return Err(format!("--probes takes 2..={maximum} for this sampler"));
        }
        let implicit_target = target.is_none();
        let (source, target) = match item {
            Some(name) => {
                let target = target
                    .unwrap_or_else(|| QName::new(&name.module, format!("{}_learned", name.name)));
                (Source::Teacher(name), target)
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
