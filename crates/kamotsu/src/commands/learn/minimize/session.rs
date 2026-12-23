//! A search that starts from saved measurements and saves its own.
use super::trace::{Identity, Recorder, Row, Trace};
use super::{exact, Advice, BigInt, Domain, Found, Minimize, Path, Ty, Value};

pub(super) struct Session {
    pub domain: Domain,
    prior: Vec<Row>,
    /// Saved measurements that new bounds leave out.
    pub outside: usize,
    pub rechecks: usize,
    recorder: Recorder,
}

impl Session {
    pub fn open(
        options: &Minimize,
        mut domain: Domain,
        identity: &Identity,
        output: &Ty,
    ) -> Result<Self, String> {
        if let Some(path) = options.save.as_deref().filter(|path| path.exists()) {
            let real = |path: &Path| path.canonicalize().ok();
            if options.resume.as_deref().and_then(real) != real(path) {
                return Err(format!(
                    "{} already exists. Add --resume with the same file to continue it",
                    path.display()
                ));
            }
        }
        let (mut prior, mut outside) = (Vec::new(), Vec::new());
        if let Some(path) = &options.resume {
            (prior, outside) = Trace::read(path)
                .and_then(|saved| reuse(saved, options, &mut domain, identity, output))
                .map_err(|e| format!("cannot resume: {e}"))?;
        }
        let recorder = Recorder::new(
            options.save.as_deref(),
            identity,
            options.guide.as_ref().map(ToString::to_string),
            &domain.describe(),
            &outside,
        );
        Ok(Self {
            domain,
            prior,
            outside: outside.len(),
            rechecks: 0,
            recorder,
        })
    }

    pub fn search(
        &mut self,
        options: &Minimize,
        output: &Ty,
        mut measure: impl FnMut(&[Value]) -> Result<BigInt, String>,
        advise: Option<Advice>,
        report: bool,
    ) -> Result<Found, String> {
        // The result must not rest on a value that only a file claims.
        if let Some(best) = self.prior.iter().min_by_key(|row| &row.value) {
            let value = measure(&arguments(&self.domain, best))?;
            if value != best.value {
                return Err(format!(
                    "cannot resume: {} returned {value} for the best saved input, not {}",
                    options.item, best.value
                ));
            }
            self.rechecks = 1;
        }
        for row in &self.prior {
            self.recorder.push(row);
        }
        // Find out about an unusable path before the first evaluation.
        self.recorder.write()?;
        let prior = std::mem::take(&mut self.prior);
        let recorder = &mut self.recorder;
        let found = self.domain.search(
            options,
            output,
            prior,
            |args, input, index| {
                let row = Row {
                    input: input.map(<[_]>::to_vec),
                    index,
                    value: measure(args)?,
                };
                recorder.push(&row);
                recorder.checkpoint();
                Ok(row.value)
            },
            advise,
            report,
        );
        // Keep what a failing objective did return.
        found.map_err(|e| match self.recorder.write() {
            Ok(()) if options.save.is_some() => format!("{e}. Earlier measurements were saved"),
            Ok(()) => e,
            Err(lost) => format!("{e}. Also, {lost}"),
        })
    }

    pub fn save(&mut self) -> Result<(), String> {
        self.recorder.write()
    }
}

// Split the saved measurements into those inside and outside the domain.
fn reuse(
    saved: Trace,
    options: &Minimize,
    domain: &mut Domain,
    identity: &Identity,
    output: &Ty,
) -> Result<(Vec<Row>, Vec<Row>), String> {
    let axes = match domain {
        Domain::ExactBox(shape, _) | Domain::ExactPool(shape, ..) => Some(exact::ranges(shape)),
        _ => None,
    };
    saved.check(identity, axes.as_deref(), &exact::range(output))?;
    match (&mut *domain, saved.bounds) {
        (Domain::ExactBox(_, bounds), Some(old)) => {
            if options.bounds.is_none() {
                *bounds = old;
            }
            let rows = saved.rows.into_iter().chain(saved.outside);
            Ok(rows.partition(|row| {
                let x = row.input.iter().flatten();
                x.zip(bounds.iter()).all(|(x, b)| exact::within(b, x))
            }))
        }
        (Domain::ExactBox(..), None) => Err("the saved search needs its --inputs file".into()),
        (_, Some(_)) => Err("the saved search did not use --inputs".into()),
        (domain, None) => {
            if domain.describe() != saved.domain {
                return Err("--inputs differs from the saved candidates".into());
            }
            let features = match &*domain {
                Domain::ExactPool(_, rows, _) => Some(rows),
                _ => None,
            };
            let same = |row: &Row| {
                let candidate = features.zip(row.index).and_then(|(rows, i)| rows.get(i));
                row.input.as_ref() == candidate
            };
            if !saved.rows.iter().all(same) {
                return Err("a saved input differs from its candidate".into());
            }
            Ok((saved.rows, Vec::new()))
        }
    }
}

fn arguments(domain: &Domain, row: &Row) -> Vec<Value> {
    match (domain, &row.input, row.index) {
        (Domain::Encoded(_, data), _, Some(i)) => data.arguments[i].clone(),
        (Domain::ExactBox(shape, _) | Domain::ExactPool(shape, ..), Some(x), _) => {
            shape.exact_arguments(x)
        }
        _ => unreachable!("checked saved rows"),
    }
}
