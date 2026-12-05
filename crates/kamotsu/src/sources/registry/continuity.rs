//! Compare reviewed pins and report mutable registry metadata without acquiring sources.
use super::{Candidate, Index, Pin, Result};
use crate::sources::SourceLock;
use serde::Serialize;
use std::collections::BTreeMap;
use std::fmt;

#[derive(Serialize)]
#[serde(tag = "kind", rename_all = "lowercase")]
enum ChangeKind<'a> {
    Added,
    Metadata,
    Removed,
    Rewritten,
    Moved {
        old_origin: &'a str,
        new_origin: &'a str,
    },
}

#[derive(Serialize)]
pub(crate) struct IndexChange<'a> {
    package: &'a str,
    version: &'a str,
    #[serde(flatten)]
    kind: ChangeKind<'a>,
    old: Option<&'a Candidate>,
    new: Option<&'a Candidate>,
}

impl IndexChange<'_> {
    pub fn rewritten(&self) -> bool {
        matches!(
            self.kind,
            ChangeKind::Removed | ChangeKind::Rewritten | ChangeKind::Moved { .. }
        )
    }
}

impl fmt::Display for IndexChange<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let label = match self.kind {
            ChangeKind::Added => "added",
            ChangeKind::Removed => "removed",
            ChangeKind::Rewritten => "rewritten",
            ChangeKind::Metadata => "changed metadata for",
            ChangeKind::Moved { .. } => "moved origin for",
        };
        write!(f, "{label} {}@{}", self.package, self.version)?;
        if let ChangeKind::Moved {
            old_origin,
            new_origin,
        } = self.kind
        {
            write!(f, " from {old_origin} to {new_origin}")?;
        }
        for (side, record) in [("old", self.old), ("new", self.new)] {
            match record {
                Some(c) => write!(
                    f,
                    "\n  {side}: {}",
                    serde_json::to_string(c).map_err(|_| fmt::Error)?
                )?,
                None => write!(f, "\n  {side}: absent")?,
            }
        }
        Ok(())
    }
}

#[derive(Serialize)]
pub(crate) struct Finding {
    pub package: String,
    pub version: String,
    pub unknown: bool,
    pub yanked: bool,
    pub advisory: Option<String>,
}

impl fmt::Display for Finding {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}@{}", self.package, self.version)?;
        if self.unknown {
            write!(f, " unknown to this registry")?;
        }
        if self.yanked {
            write!(f, " yanked")?;
        }
        if let Some(advisory) = &self.advisory {
            write!(f, " advisory: {advisory:?}")?;
        }
        Ok(())
    }
}

impl Index {
    // Parsing requires all versions of a name to have the same origin.
    fn origin(&self, name: &str) -> Option<&str> {
        self.packages
            .get(name)?
            .first()
            .map(|record| record.pin.url.as_str())
    }

    fn records(&self) -> impl Iterator<Item = ((&str, &str), &Candidate)> {
        self.packages.iter().flat_map(|(name, entries)| {
            entries
                .iter()
                .map(move |c| ((name.as_str(), c.version.as_str()), c))
        })
    }

    pub fn diff<'a>(&'a self, next: &'a Index) -> Result<Vec<IndexChange<'a>>> {
        if self.registry != next.registry {
            return Err(format!(
                "registry name changed from {:?} to {:?}",
                self.registry, next.registry
            ));
        }
        let mut records = BTreeMap::new();
        for (key, record) in self.records() {
            records.insert(key, (Some(record), None));
        }
        for (key, record) in next.records() {
            records.entry(key).or_default().1 = Some(record);
        }
        let mut changes = Vec::new();
        for ((package, version), (old, new)) in records {
            let kind = match (old, new) {
                (None, Some(b)) => match self.origin(package) {
                    Some(url) if url != b.pin.url => ChangeKind::Moved {
                        old_origin: url,
                        new_origin: &b.pin.url,
                    },
                    _ => ChangeKind::Added,
                },
                (Some(_), None) => ChangeKind::Removed,
                (Some(a), Some(b)) if a.pin != b.pin => ChangeKind::Rewritten,
                (Some(a), Some(b)) if a != b => ChangeKind::Metadata,
                _ => continue,
            };
            changes.push(IndexChange {
                package,
                version,
                kind,
                old,
                new,
            });
        }
        Ok(changes)
    }

    fn record(&self, name: &str, version: &str) -> Option<&Candidate> {
        self.packages
            .get(name)?
            .iter()
            .find(|entry| entry.version == version)
    }

    pub fn check_lock(&self, lock: &SourceLock) -> Result<()> {
        let selection = lock
            .registry
            .as_ref()
            .ok_or("source lock has no registry selection")?;
        let mut errors = Vec::new();
        for (name, version) in &selection.versions {
            let old = &lock.packages[name];
            let entry = self.record(name, version);
            if entry.is_some_and(|c| &c.pin == old) {
                continue;
            }
            let new = match entry {
                Some(c) => serde_json::to_string(&c.pin).map_err(|e| e.to_string())?,
                None => match self.origin(name) {
                    Some(origin) if origin != old.url => {
                        format!("absent; registry origin for {name} is now {origin}")
                    }
                    _ => "absent".into(),
                },
            };
            let old = serde_json::to_string(old).map_err(|e| e.to_string())?;
            errors.push(format!(
                "registry record {name}@{version} differs from the lock: old {old}, new {new}"
            ));
        }
        if errors.is_empty() {
            Ok(())
        } else {
            Err(errors.join("\n"))
        }
    }

    pub fn findings(
        &self,
        versions: &BTreeMap<String, String>,
        pins: &BTreeMap<String, Pin>,
    ) -> Vec<Finding> {
        let mut findings = Vec::new();
        for (name, version) in versions {
            let entry = self
                .record(name, version)
                .filter(|c| pins.get(name) == Some(&c.pin));
            if entry.is_some_and(|c| !c.yanked && c.advisory.is_none()) {
                continue;
            }
            findings.push(Finding {
                package: name.clone(),
                version: version.clone(),
                unknown: entry.is_none(),
                yanked: entry.is_some_and(|c| c.yanked),
                advisory: entry.and_then(|c| c.advisory.clone()),
            });
        }
        findings
    }
}
