//! Save the measurements of a search and read them back. A saved file is
//! untrusted: every value is checked against the current function's types and
//! the file's own domain before a search may use it.
use super::{exact, json, BigInt, Json};
use crate::commands::write_atomic;
use std::collections::BTreeSet;
use std::io::Read;
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};

pub(super) const SCHEMA: &str = "makoto.learn.observations.v1";

/// One measurement. Box searches have an input, sequence pools an index and
/// numeric pools both.
#[derive(Clone, Debug, PartialEq)]
pub(super) struct Row {
    pub input: Option<Vec<BigInt>>,
    pub index: Option<usize>,
    pub value: BigInt,
}

impl Row {
    pub fn json(&self) -> Json {
        let mut row = json!({"value": self.value.to_string()});
        if let Some(i) = self.index {
            row["index"] = json!(i);
        }
        if let Some(x) = &self.input {
            row["input"] = json!(exact::strings(x));
        }
        row
    }
}

/// What the measurements belong to.
#[derive(Clone, Debug, PartialEq)]
pub(super) struct Identity {
    pub item: String,
    pub teacher_model: String,
    pub input_types: Vec<String>,
    pub output_type: String,
}

#[derive(Debug)]
pub(super) struct Trace {
    pub identity: Identity,
    pub guide: Option<String>,
    pub domain: Json,
    /// The intervals of a box. A pool has none.
    pub bounds: Option<Vec<exact::Bound>>,
    pub rows: Vec<Row>,
    /// Measurements from an earlier domain that the last one excluded.
    pub outside: Vec<Row>,
}

fn number(value: &Json) -> Option<BigInt> {
    let text = value.as_str()?;
    super::super::options::decimal(text).filter(|n| n.to_string() == text)
}

fn text(value: &Json) -> Option<String> {
    value.as_str().map(str::to_owned)
}

fn numbers(value: &Json) -> Option<Vec<BigInt>> {
    value.as_array()?.iter().map(number).collect()
}

fn inside(bounds: &[exact::Bound], x: &[BigInt]) -> bool {
    x.len() == bounds.len() && x.iter().zip(bounds).all(|(x, b)| exact::within(b, x))
}

fn intervals(domain: &Json) -> Option<Vec<exact::Bound>> {
    let side = |name: &str| -> Option<Vec<Option<BigInt>>> {
        let ends = domain[name].as_array()?.iter();
        ends.map(|v| {
            if v.is_null() {
                Some(None)
            } else {
                number(v).map(Some)
            }
        })
        .collect()
    };
    let (min, max) = (side("min")?, side("max")?);
    let bounds: Vec<exact::Bound> = min.into_iter().zip(max).collect();
    let ordered = |b: &exact::Bound| !matches!(b, (Some(l), Some(h)) if l > h);
    let same = domain["min"].as_array()?.len() == domain["max"].as_array()?.len();
    (same && !bounds.is_empty() && bounds.iter().all(ordered)).then_some(bounds)
}

impl Trace {
    pub fn read(path: &Path) -> Result<Self, String> {
        const LIMIT: u64 = 1 << 30;
        let at = |e: String| format!("{}: {e}", path.display());
        let mut bytes = vec![];
        std::fs::File::open(path)
            .and_then(|f| f.take(LIMIT + 1).read_to_end(&mut bytes))
            .map_err(|e| format!("cannot read {}: {e}", path.display()))?;
        if bytes.len() as u64 > LIMIT {
            return Err(at("exceeds 1 GiB".into()));
        }
        let json =
            serde_json::from_slice(&bytes).map_err(|e| at(format!("not a saved search ({e})")))?;
        Self::parse(&json).map_err(at)
    }

    fn parse(json: &Json) -> Result<Self, String> {
        const FIELDS: [&str; 9] = [
            "schema",
            "item",
            "teacher_model",
            "input_types",
            "output_type",
            "guide",
            "domain",
            "observations",
            "outside_domain",
        ];
        let fields = json.as_object().ok_or("not a saved search")?;
        if json["schema"] != SCHEMA {
            return Err(format!("expected the schema {SCHEMA}"));
        }
        if let Some(name) = fields.keys().find(|k| !FIELDS.contains(&k.as_str())) {
            return Err(format!("unknown field `{name}`"));
        }
        let field = |name: &str| text(&json[name]).ok_or_else(|| format!("invalid `{name}`"));
        let types = json["input_types"].as_array();
        let types = types.and_then(|types| types.iter().map(text).collect());
        let guide = match &json["guide"] {
            Json::Null => None,
            _ => Some(field("guide")?),
        };
        let domain = json["domain"].clone();
        let bounds = match domain["kind"].as_str() {
            Some("box") => Some(intervals(&domain).ok_or("invalid `domain`")?),
            Some(_) if domain["rows"].is_u64() && domain["digest"].is_string() => None,
            _ => return Err("invalid `domain`".into()),
        };
        let mut trace = Self {
            identity: Identity {
                item: field("item")?,
                teacher_model: field("teacher_model")?,
                input_types: types.ok_or("invalid `input_types`")?,
                output_type: field("output_type")?,
            },
            guide,
            domain,
            bounds,
            rows: Vec::new(),
            outside: Vec::new(),
        };
        let mut seen = BTreeSet::new();
        for (name, within) in [("observations", true), ("outside_domain", false)] {
            let rows = json[name].as_array();
            for (i, row) in rows
                .ok_or_else(|| format!("invalid `{name}`"))?
                .iter()
                .enumerate()
            {
                let row = trace
                    .row(row, within, &mut seen)
                    .map_err(|e| format!("{name} row {i}: {e}"))?;
                if within {
                    trace.rows.push(row);
                } else {
                    trace.outside.push(row);
                }
            }
        }
        Ok(trace)
    }

    fn row(
        &self,
        row: &Json,
        within: bool,
        seen: &mut BTreeSet<(Option<usize>, Vec<BigInt>)>,
    ) -> Result<Row, String> {
        let fields = row.as_object().ok_or("expected an object")?;
        if let Some(name) = fields
            .keys()
            .find(|k| !["index", "input", "value"].contains(&k.as_str()))
        {
            return Err(format!("unknown field `{name}`"));
        }
        let value = number(&row["value"]).ok_or("the value needs a plain decimal string")?;
        let input = match fields.get("input") {
            None => None,
            Some(x) => Some(numbers(x).ok_or("the input needs plain decimal strings")?),
        };
        let index = match fields.get("index") {
            None => None,
            Some(i) => {
                let i = i.as_u64().ok_or("the index needs a nonnegative integer")?;
                Some(usize::try_from(i).map_err(|_| "the index is too large")?)
            }
        };
        match (&self.bounds, &input, index) {
            (Some(bounds), Some(x), None) => {
                if x.len() != bounds.len() {
                    return Err(format!("expected {} coordinates", bounds.len()));
                }
                if inside(bounds, x) != within {
                    let side = if within { "outside" } else { "inside" };
                    return Err(format!("the input is {side} the saved domain"));
                }
            }
            (None, _, Some(i)) if within => {
                if self.domain["rows"].as_u64().is_none_or(|n| i as u64 >= n) {
                    return Err("the index is outside the pool".into());
                }
            }
            _ => return Err("the row does not match the kind of domain".into()),
        }
        // An index identifies a pool row even when its features repeat.
        let key = match index {
            Some(_) => (index, Vec::new()),
            None => (None, input.clone().unwrap_or_default()),
        };
        if !seen.insert(key) {
            return Err("the input was already measured in an earlier row".into());
        }
        Ok(Row {
            input,
            index,
            value,
        })
    }

    /// Reject measurements of another function or an impossible type.
    pub fn check(
        &self,
        identity: &Identity,
        axes: Option<&[exact::Bound]>,
        output: &exact::Bound,
    ) -> Result<(), String> {
        let (old, new) = (&self.identity, identity);
        if old.item != new.item {
            return Err(format!("the saved search measured {}", old.item));
        }
        if (&old.input_types, &old.output_type) != (&new.input_types, &new.output_type) {
            return Err(format!(
                "the saved search has the signature ({}) -> {}",
                old.input_types.join(", "),
                old.output_type
            ));
        }
        if old.teacher_model != new.teacher_model {
            return Err(format!(
                "{} has changed since the search was saved",
                new.item
            ));
        }
        for row in self.rows.iter().chain(&self.outside) {
            let typed = match (axes, &row.input) {
                (Some(axes), Some(x)) => inside(axes, x),
                _ => true,
            };
            if !typed || !exact::within(output, &row.value) {
                return Err("a saved measurement does not fit the function's types".into());
            }
        }
        if let (Some(axes), Some(bounds)) = (axes, &self.bounds) {
            let ends = |b: &exact::Bound| b.0.iter().chain(&b.1).cloned().collect::<Vec<_>>();
            let fits = |(axis, b): (&exact::Bound, &exact::Bound)| {
                ends(b).iter().all(|x| exact::within(axis, x))
                    && (b.0.is_some() || axis.0.is_none())
                    && (b.1.is_some() || axis.1.is_none())
            };
            if axes.len() != bounds.len() || !axes.iter().zip(bounds).all(fits) {
                return Err("the saved domain does not fit the function's types".into());
            }
        }
        Ok(())
    }

    /// The position of the first lowest measurement.
    pub fn best(&self) -> Option<usize> {
        (0..self.rows.len()).min_by_key(|&i| &self.rows[i].value)
    }

    /// A table for people, with a star at the best measurement.
    pub fn text(&self) -> String {
        let place = |row: &Row| {
            let index = row.index.map(|i| format!("input row {i}"));
            let input = row.input.as_ref();
            let input = input.map(|x| format!("[{}]", exact::strings(x).join(", ")));
            index.into_iter().chain(input).collect::<Vec<_>>().join(" ")
        };
        let best = self.best();
        let id = &self.identity;
        let types = id.input_types.join(", ");
        let mut out = format!("{}({types}) -> {}\n", id.item, id.output_type);
        for (i, row) in self.rows.iter().enumerate() {
            let mark = if best == Some(i) { '*' } else { ' ' };
            out += &format!("{mark}{:5}  {} -> {}\n", i + 1, place(row), row.value);
        }
        for row in &self.outside {
            out += &format!("outside {} -> {}\n", place(row), row.value);
        }
        out + &match best {
            Some(i) => format!(
                "Best measured output {} at {}, evaluation {} of {}.\n",
                self.rows[i].value,
                place(&self.rows[i]),
                i + 1,
                self.rows.len()
            ),
            None => "No measurements in the domain.\n".into(),
        }
    }

    pub fn report(&self) -> Json {
        let rows = |rows: &[Row]| rows.iter().map(Row::json).collect::<Vec<_>>();
        let best = self.best().map(|i| {
            let mut best = self.rows[i].json();
            best["evaluation"] = json!(i);
            best
        });
        json!({
            "schema": SCHEMA, "item": self.identity.item,
            "teacher_model": self.identity.teacher_model,
            "input_types": self.identity.input_types, "output_type": self.identity.output_type,
            "guide": self.guide, "domain": self.domain, "evaluations": self.rows.len(),
            "observations": rows(&self.rows), "outside_domain": rows(&self.outside), "best": best
        })
    }
}

/// Keeps every completed measurement and writes them to a file while the
/// search runs. Slow objectives reach the file after each call.
pub(super) struct Recorder {
    path: Option<PathBuf>,
    head: String,
    rows: String,
    tail: String,
    written: Instant,
    cost: Duration,
}

impl Recorder {
    pub fn new(
        path: Option<&Path>,
        identity: &Identity,
        guide: Option<String>,
        domain: &Json,
        outside: &[Row],
    ) -> Self {
        let mut head = format!("{{\n\"schema\": \"{SCHEMA}\"");
        for (name, value) in [
            ("item", json!(identity.item)),
            ("teacher_model", json!(identity.teacher_model)),
            ("input_types", json!(identity.input_types)),
            ("output_type", json!(identity.output_type)),
            ("guide", json!(guide)),
            ("domain", domain.clone()),
        ] {
            head += &format!(",\n\"{name}\": {value}");
        }
        head += ",\n\"observations\": [";
        let outside: Vec<_> = outside.iter().map(|r| format!("\n{}", r.json())).collect();
        Self {
            path: path.map(Path::to_owned),
            head,
            rows: String::new(),
            tail: format!("\n],\n\"outside_domain\": [{}\n]\n}}\n", outside.join(",")),
            written: Instant::now(),
            cost: Duration::ZERO,
        }
    }

    pub fn push(&mut self, row: &Row) {
        if self.path.is_none() {
            return;
        }
        self.rows += if self.rows.is_empty() { "\n" } else { ",\n" };
        self.rows += &row.json().to_string();
    }

    /// Write if the last file is old enough. A failure here waits for the
    /// final write, so that a full disk does not discard a running search.
    pub fn checkpoint(&mut self) {
        let pause = Duration::from_secs(1).max(self.cost * 20);
        if self.written.elapsed() >= pause {
            let _ = self.write();
        }
    }

    pub fn write(&mut self) -> Result<(), String> {
        let Some(path) = &self.path else {
            return Ok(());
        };
        let start = Instant::now();
        let bytes = [&*self.head, &self.rows, &self.tail].concat();
        let result = write_atomic(path, bytes.as_bytes());
        self.written = Instant::now();
        self.cost = start.elapsed();
        result.map_err(|e| format!("cannot save the search to {}: {e}", path.display()))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn identity() -> Identity {
        Identity {
            item: "cost::loss".into(),
            teacher_model: "sha256:12".into(),
            input_types: vec!["BigInt".into(), "[i8; 1]".into()],
            output_type: "BigInt".into(),
        }
    }

    fn row(x: i64, y: BigInt) -> Row {
        Row {
            input: Some(vec![x.into(), 3.into()]),
            index: None,
            value: y,
        }
    }

    #[test]
    fn written_measurements_read_back_exactly() {
        let dir = std::env::temp_dir().join(format!("makoto-trace-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let path = dir.join("run.json");
        let wide = BigInt::from(-3) << 5000usize;
        let bounds = vec![
            (Some(BigInt::from(-9)), None),
            (None, Some(BigInt::from(3))),
        ];
        let domain = exact::describe(&bounds);
        let outside = [row(-10, 1.into())];
        let guide = Some("cost::near".to_owned());
        let mut recorder = Recorder::new(Some(&path), &identity(), guide, &domain, &outside);
        // An unfinished search leaves a readable file after every write.
        let rows = [row(4, 17.into()), row(-9, wide.clone()), row(7, wide)];
        for n in 0..=rows.len() {
            recorder.write().unwrap();
            let saved = Trace::read(&path).unwrap();
            assert_eq!(saved.rows, rows[..n]);
            assert_eq!(saved.outside, outside);
            assert_eq!(saved.identity, identity());
            assert_eq!(saved.bounds.as_ref(), Some(&bounds));
            assert_eq!(saved.guide.as_deref(), Some("cost::near"));
            if let Some(row) = rows.get(n) {
                recorder.push(row);
            }
        }
        let saved = Trace::read(&path).unwrap();
        assert_eq!(saved.best(), Some(1));
        assert_eq!(saved.report()["best"]["evaluation"], 1);
        let text = saved.text();
        assert!(text.starts_with("cost::loss(BigInt, [i8; 1]) -> BigInt\n"));
        assert!(text.contains("*    2  [-9, 3] -> -"));
        assert!(text.contains("outside [-10, 3] -> 1\n"));
        assert!(text.contains(", evaluation 2 of 3."));
        assert_eq!(std::fs::read_dir(&dir).unwrap().count(), 1);
        std::fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn a_saved_value_must_fit_the_declared_types() {
        let any = (None, None);
        let bounds = [any.clone(), any.clone()];
        let domain = exact::describe(&bounds);
        let json = json!({"schema": SCHEMA, "item": "cost::loss", "teacher_model": "sha256:12",
            "input_types": ["BigInt", "[i8; 1]"], "output_type": "BigInt", "domain": domain,
            "observations": [row(1, 5.into()).json()], "outside_domain": []});
        let trace = Trace::parse(&json).unwrap();
        let small = (Some(BigInt::from(-128)), Some(BigInt::from(127)));
        let low = (None, Some(BigInt::from(4)));
        trace.check(&identity(), Some(&bounds), &any).unwrap();
        // An open side cannot belong to an i8, and 5 exceeds a maximum of 4.
        let axes = [any.clone(), small];
        let error = trace.check(&identity(), Some(&axes), &any).unwrap_err();
        assert!(error.contains("domain does not fit"), "{error}");
        let error = trace.check(&identity(), Some(&bounds), &low).unwrap_err();
        assert!(error.contains("measurement does not fit"), "{error}");
    }
}
