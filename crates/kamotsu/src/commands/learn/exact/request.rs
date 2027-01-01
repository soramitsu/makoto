//! Options of the exact path. The original parser keeps its own limits, so
//! this one also accepts error budgets of any size and an omitted budget.
use super::super::options::{decimal, qualified};
use makoto_core::QName;
use makoto_learn::exact::Family;
use num_bigint::BigInt;
use std::path::PathBuf;

pub(super) enum Source {
    Teacher(QName),
    Examples(PathBuf),
}

pub(super) struct Request {
    pub source: Source,
    pub target: QName,
    pub implicit_target: bool,
    pub out: Option<PathBuf>,
    pub max_error: BigInt,
    pub family: Family,
    /// Prefer a smaller measured error to a smaller model.
    pub accurate: bool,
    pub samples: Option<usize>,
    pub inputs: Option<PathBuf>,
    pub bounds: Option<String>,
    pub probes: Option<usize>,
}

pub(super) const MAX_SAMPLES: usize = 65536;

impl Request {
    pub fn parse(args: &[String]) -> Result<Self, String> {
        let (mut item, mut examples, mut target, mut out) = (None, None, None, None);
        let (mut max_error, mut family, mut accurate) = (None, None, None);
        let (mut samples, mut inputs, mut bounds, mut probes) = (None, None, None, None);
        let mut selection = false;
        let count = |s: &str, flag: &str, min: usize| {
            s.parse::<usize>()
                .ok()
                .filter(|n| (min..=MAX_SAMPLES).contains(n))
                .ok_or_else(|| format!("{flag} takes {min}..={MAX_SAMPLES}"))
        };
        let mut it = args.iter().map(String::as_str);
        while let Some(flag) = it.next() {
            let value = it
                .next()
                .filter(|v| !v.is_empty() && !v.starts_with("--"))
                .ok_or_else(|| format!("expected a value after `{flag}`"))?;
            match flag {
                "--item" if item.is_none() => item = Some(qualified(value)?),
                "--examples" if examples.is_none() => examples = Some(PathBuf::from(value)),
                "--as" if target.is_none() => target = Some(qualified(value)?),
                "--out" if out.is_none() => out = Some(PathBuf::from(value)),
                "--max-error" if max_error.is_none() => {
                    let n = decimal(value).filter(|n| *n >= BigInt::default());
                    max_error = Some(n.ok_or("--max-error takes a nonnegative decimal integer")?);
                }
                "--architecture" if family.is_none() => {
                    family = Some(match value {
                        "auto" => Family::Auto,
                        "constant" => Family::Constant,
                        "affine" => Family::Affine,
                        "polynomial" => Family::Polynomial,
                        "piecewise" | "tree" | "relu" => Family::Piecewise,
                        "table" => Family::Table,
                        _ => {
                            return Err("exact learning supports --architecture auto, constant, affine, polynomial, piecewise, tree, relu or table".into())
                        }
                    });
                }
                "--optimize" if accurate.is_none() => {
                    accurate = Some(match value {
                        "accuracy" => true,
                        "latency" | "size" => false,
                        _ => return Err("--optimize takes latency, accuracy or size".into()),
                    });
                }
                "--selection" if !selection && value == "static" => selection = true,
                "--samples" if samples.is_none() => samples = Some(count(value, flag, 2)?),
                "--probes" if probes.is_none() => probes = Some(count(value, flag, 0)?),
                "--inputs" if inputs.is_none() => inputs = Some(PathBuf::from(value)),
                "--bounds" if bounds.is_none() => bounds = Some(value.to_owned()),
                _ => {
                    return Err(format!(
                        "unexpected or repeated exact learn option `{flag}`"
                    ))
                }
            }
        }
        if inputs.is_some() && (samples.is_some() || bounds.is_some()) {
            return Err("choose --inputs or generated samples with --samples and --bounds".into());
        }
        let implicit_target = target.is_none();
        let (source, target) = match (item, examples) {
            (Some(name), None) => {
                let target = target
                    .unwrap_or_else(|| QName::new(&name.module, format!("{}_learned", name.name)));
                (Source::Teacher(name), target)
            }
            (None, Some(path)) => {
                if samples.is_some() || inputs.is_some() || bounds.is_some() || probes.is_some() {
                    return Err("--examples has no function to query with --samples, --inputs, --bounds or --probes".into());
                }
                let target = target.unwrap_or_else(|| QName::new("model", "predict"));
                (Source::Examples(path), target)
            }
            _ => {
                return Err(
                    "learn requires exactly one of --item MODULE::FN and --examples FILE".into(),
                )
            }
        };
        Ok(Self {
            source,
            target,
            implicit_target,
            out,
            max_error: max_error.unwrap_or_default(),
            family: family.unwrap_or(Family::Auto),
            accurate: accurate.unwrap_or(false),
            samples,
            inputs,
            bounds,
            probes,
        })
    }
}
