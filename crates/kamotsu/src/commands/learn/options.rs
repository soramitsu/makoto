use makoto_core::QName;
use makoto_learn::{Architecture, Objective};
use std::path::PathBuf;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Structure {
    Auto,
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

#[derive(Debug, PartialEq)]
pub(super) enum Task {
    Approx {
        structure: Structure,
        learned_length: bool,
        core_identity: bool,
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
pub struct Options {
    pub(super) item: QName,
    pub(super) target: QName,
    pub(super) task: Task,
    pub(super) out: Option<PathBuf>,
    pub(super) native: bool,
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
}

impl Minimize {
    pub fn parse(args: &[String]) -> Result<Self, String> {
        let (mut item, mut probes, mut at_most, mut inputs) = (None, None, None, None);
        let mut minimize = false;
        let mut bounds = None;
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
                "--at-most" if at_most.is_none() => {
                    let s = value()?;
                    at_most = Some(
                        s.parse::<i128>()
                            .map(num_bigint::BigInt::from)
                            .or_else(|_| s.parse::<u128>().map(num_bigint::BigInt::from))
                            .map_err(|_| "--at-most takes a Makoto integer in decimal")?,
                    );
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
        let mut learned_length = None;
        let mut equivalence = None;
        let mut it = args.iter().map(String::as_str);
        while let Some(flag) = it.next() {
            let value = it
                .next()
                .filter(|v| !v.is_empty() && !v.starts_with("--"))
                .ok_or_else(|| format!("expected a value after `{flag}`"))?;
            match flag {
                "--item" if item.is_none() => item = Some(qualified(value)?),
                "--as" if target.is_none() => target = Some(qualified(value)?),
                "--out" if out.is_none() => out = Some(value.into()),
                "--max-error" if limit.is_none() && keys.is_none() => {
                    limit = Some(
                        value
                            .parse::<u32>()
                            .map_err(|_| "--max-error takes a nonnegative u32")?,
                    );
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
                    use makoto_learn::geometry::MAX_PROBES;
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
                    if matches!(value, "gnn" | "fold") {
                        structure = if value == "gnn" {
                            Structure::Gnn
                        } else {
                            Structure::Fold
                        };
                        continue;
                    }
                    architecture = Some(
                        [Auto, Constant, Affine, Tree, Relu, Deep, Scale, Geometry, Conic]
                            .into_iter()
                            .find(|a| a.name() == value)
                            .ok_or(
                                "--architecture takes auto, constant, affine, tree, relu, deep, scale, geometry, conic, gnn or fold",
                            )?,
                    );
                }
                "--output-length" if learned_length.is_none() => {
                    if value != "learned" {
                        return Err("--output-length takes learned".into());
                    }
                    learned_length = Some(true);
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
        let objective = optimize.unwrap_or(Objective::Latency);
        let native = native.unwrap_or(objective == Objective::Latency);
        if native && objective != Objective::Latency {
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
        if learned_length.is_some()
            && (probes.is_some()
                || keys.is_some()
                || !matches!(architecture, None | Some(Architecture::Auto)))
        {
            return Err("--output-length learned requires a graph or tree vector model".into());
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
                learned_length: learned_length.unwrap_or(false),
                core_identity: equivalence.as_deref() == Some(std::path::Path::new("all")),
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
            item: item.ok_or("learn requires --item MODULE::FN")?,
            target: target.ok_or("learn requires --as MODULE::FN")?,
            task,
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
        let p = parse(&format!(
            "{prefix} --max-error 0 --out result --optimize latency"
        ))
        .unwrap();
        assert_eq!(
            p.task,
            Task::Approx {
                structure: Structure::Auto,
                learned_length: false,
                core_identity: false,
                hops: None,
                hidden: HiddenWidth::Adaptive,
                max_error: 0,
                architecture: None,
                objective: Objective::Latency,
                sampling: Sampling::Exhaustive,
                probes: None,
            }
        );
        assert_eq!(p.out.unwrap(), PathBuf::from("result"));
        assert_eq!(
            parse(&format!("{prefix} --keys data")).unwrap().task,
            Task::Lookup("data".into())
        );
    }
}
