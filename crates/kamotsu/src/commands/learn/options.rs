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
        hops: Option<usize>,
        hidden: HiddenWidth,
        max_error: u32,
        architecture: Option<Architecture>,
        objective: Objective,
        sampling: Sampling,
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
}

fn qualified(text: &str) -> Result<QName, String> {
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
        let mut out = None;
        let mut optimize = None;
        let mut native = None;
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
                        [Auto, Constant, Affine, Tree, Relu, Deep, Scale]
                            .into_iter()
                            .find(|a| a.name() == value)
                            .ok_or(
                                "--architecture takes auto, constant, affine, tree, relu, deep, scale, gnn or fold",
                            )?,
                    );
                }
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
            && (structure == Structure::Fold
                || !matches!(architecture, None | Some(Architecture::Auto)))
        {
            return Err("--hops and --hidden-width require --architecture gnn or auto".into());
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
                hops,
                hidden: hidden.unwrap_or(HiddenWidth::Adaptive),
                max_error: limit.ok_or("learn requires --max-error N or --keys FILE")?,
                architecture,
                objective,
                sampling: sampling.unwrap_or(Sampling::Exhaustive),
            }
        };
        Ok(Self {
            item: item.ok_or("learn requires --item MODULE::FN")?,
            target: target.ok_or("learn requires --as MODULE::FN")?,
            task,
            native,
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
            "--max-error 1 --hidden-width 0",
            "--max-error 1 --hidden-width 5",
            "--max-error 1 --hidden-width 2 --hidden-width auto",
            "--max-error 1 --architecture fold --hidden-width 1",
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
                hops: None,
                hidden: HiddenWidth::Adaptive,
                max_error: 0,
                architecture: None,
                objective: Objective::Latency,
                sampling: Sampling::Exhaustive
            }
        );
        assert_eq!(p.out.unwrap(), PathBuf::from("result"));
        assert_eq!(
            parse(&format!("{prefix} --keys data")).unwrap().task,
            Task::Lookup("data".into())
        );
    }
}
