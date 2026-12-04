//! An immutable, order-independent registry snapshot. Index entries locate packages;
//! dependency constraints come exclusively from their verified source manifests.
use super::objects::{regular, Pin};
use makoto_base::{digest, to_canonical, Digest, DigestKind};
use ofuda::{names, Manifest, VersionRange};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, VecDeque};
use std::path::Path;

type Result<T> = std::result::Result<T, String>;
type Solution = BTreeMap<String, (String, Pin)>;

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Document {
    format: u32,
    registry: String,
    packages: Vec<Entry>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Entry {
    name: String,
    version: String,
    url: String,
    revision: String,
    sha256: String,
    #[serde(default)]
    yanked: bool,
}

#[derive(Clone, Serialize)]
struct Candidate {
    version: String,
    pin: Pin,
    yanked: bool,
}

pub(crate) struct Index {
    pub registry: String,
    pub digest: Digest,
    packages: BTreeMap<String, Vec<Candidate>>,
}

impl Index {
    pub fn read(path: &Path) -> Result<Self> {
        let bytes = regular(path)?.0;
        let text = std::str::from_utf8(&bytes).map_err(|e| format!("{}: {e}", path.display()))?;
        Self::parse(text).map_err(|e| format!("{}: {e}", path.display()))
    }

    fn parse(text: &str) -> Result<Self> {
        let doc: Document =
            toml::from_str(text).map_err(|e| format!("invalid registry index: {e}"))?;
        if doc.format != 1 {
            return Err(format!("unsupported registry index format {}", doc.format));
        }
        if !names::is_package_name(&doc.registry) || doc.packages.is_empty() {
            return Err("an index requires a valid registry name and at least one package".into());
        }
        let mut packages = BTreeMap::<String, Vec<Candidate>>::new();
        for e in doc.packages {
            let pin = Pin {
                url: e.url,
                revision: e.revision,
                sha256: e.sha256,
            };
            pin.validate(&e.name)?;
            if !names::is_version(&e.version) {
                return Err(format!("invalid package version {}@{}", e.name, e.version));
            }
            let records = packages.entry(e.name.clone()).or_default();
            if records.first().is_some_and(|c| c.pin.url != pin.url) {
                return Err(format!(
                    "registry package {} has multiple Git origins",
                    e.name
                ));
            }
            records.push(Candidate {
                version: e.version,
                pin,
                yanked: e.yanked,
            });
        }
        for (name, entries) in &mut packages {
            sort_versions(entries);
            if let Some(pair) = entries.windows(2).find(|p| p[0].version == p[1].version) {
                return Err(format!(
                    "duplicate registry entry {name}@{}",
                    pair[0].version
                ));
            }
        }
        let canonical = to_canonical(&serde_json::json!([
            "makoto.registry-index.v1",
            doc.registry,
            packages
        ]))
        .map_err(|e| e.to_string())?;
        Ok(Self {
            digest: digest(DigestKind::Source, canonical.as_bytes()),
            registry: doc.registry,
            packages,
        })
    }

    /// A targeted update holds every other reachable lock entry fixed. Missing historical
    /// entries can still be reproduced from the reviewed pin and its verified manifest.
    pub fn resolve(
        &self,
        root: &str,
        root_range: &str,
        locked: &BTreeMap<String, Pin>,
        update: Option<&str>,
        read: impl FnMut(&str, &Pin) -> Result<Manifest>,
    ) -> Result<Solution> {
        if !names::is_package_name(root) {
            return Err(format!("invalid registry root {root:?}"));
        }
        let mut state = State::default();
        state.requirements.insert(
            root.to_owned(),
            vec![Requirement::new(None, root_range, None)?],
        );
        state.depth.insert(root.to_owned(), 0);
        let mut solver = Solver {
            index: self,
            root,
            locked,
            update,
            read,
            manifests: BTreeMap::new(),
        };
        solver.search(state).map_err(|err| match err {
            Failure::Conflict(conflict) => conflict.message,
            Failure::Invalid(reason) => reason,
        })
    }
}

fn sort_versions(candidates: &mut [Candidate]) {
    candidates.sort_by_cached_key(|c| {
        std::cmp::Reverse(names::version_components(&c.version).expect("validated version"))
    });
}

#[derive(Clone)]
struct Requirement {
    from: Option<String>,
    text: String,
    range: VersionRange,
    path: Option<String>,
}

impl Requirement {
    fn new(from: Option<&str>, text: &str, path: Option<&str>) -> Result<Self> {
        Ok(Self {
            from: from.map(str::to_owned),
            text: text.to_owned(),
            range: VersionRange::parse(text)?,
            path: path.map(str::to_owned),
        })
    }
}

#[derive(Clone, Default)]
struct State {
    selected: BTreeMap<String, Candidate>,
    requirements: BTreeMap<String, Vec<Requirement>>,
    depth: BTreeMap<String, usize>,
}

impl State {
    /// Each ancestor maps to its next hop toward `name`. One breadth-first walk gives a
    /// short path for diagnostics and detects cycles even across a shared dependency.
    fn ancestors(&self, name: &str) -> BTreeMap<String, String> {
        let mut toward = BTreeMap::from([(name.to_owned(), String::new())]);
        let mut todo = VecDeque::from([name.to_owned()]);
        while let Some(child) = todo.pop_front() {
            for parent in self.requirements[&child]
                .iter()
                .filter_map(|r| r.from.as_ref())
            {
                if !toward.contains_key(parent) {
                    toward.insert(parent.clone(), child.clone());
                    todo.push_back(parent.clone());
                }
            }
        }
        toward
    }

    fn path(&self, toward: &BTreeMap<String, String>, start: &str) -> String {
        let mut path = Vec::new();
        let mut at = start;
        while !at.is_empty() {
            path.push(format!("{at}@{}", self.selected[at].version));
            at = &toward[at];
        }
        path.join(" -> ")
    }

    fn matches(&self, name: &str, version: &str) -> bool {
        self.requirements[name]
            .iter()
            .all(|r| r.range.matches(version))
    }

    fn explain(&self, root: &str, name: &str, candidates: &[Candidate], held: bool) -> String {
        let mut reasons = Vec::new();
        for req in &self.requirements[name] {
            if let Some(parent) = &req.from {
                let path = self.path(&self.ancestors(parent), root);
                let declaration = match &req.path {
                    Some(dir) => format!("path {dir:?}"),
                    None => format!("version {:?}", req.text),
                };
                reasons.push(format!(
                    "  {path}: {parent}/Kamotsu.toml [dependencies.{name}] requires {declaration}"
                ));
            } else {
                reasons.push(format!("  requested root {name} {}", req.text));
            }
        }
        reasons.sort();
        let versions: Vec<_> = candidates.iter().map(|c| c.version.as_str()).collect();
        let problem = match self.selected.get(name) {
            Some(selected) => format!(
                "selected {name}@{} conflicts with the accumulated requirements",
                selected.version
            ),
            None => format!("no compatible registry version of {name}"),
        };
        let mut explanation = format!(
            "{problem}; eligible versions: [{}]\n{}",
            versions.join(", "),
            reasons.join("\n")
        );
        if held {
            explanation.push_str(&format!("\n  {name} is held at its reviewed pin; changing it requires expanding the update to include {name}"));
        }
        explanation
    }

    fn expand(&mut self, name: &str, manifest: &Manifest, registry: &str) -> Result<()> {
        let ancestors = self.ancestors(name);
        let depth = self.depth[name] + 1;
        let mut add = |to: &String, range: &str, path: Option<&str>| {
            if ancestors.contains_key(to) {
                return Err(format!(
                    "registry dependency cycle: {} -> {to}",
                    self.path(&ancestors, to)
                ));
            }
            self.requirements
                .entry(to.clone())
                .or_default()
                .push(Requirement::new(Some(name), range, path)?);
            self.depth
                .entry(to.clone())
                .and_modify(|d| *d = (*d).min(depth))
                .or_insert(depth);
            Ok(())
        };
        for (dep, request) in &manifest.registry_dependencies {
            if request.registry != registry {
                return Err(format!("{name}@{} Kamotsu.toml [dependencies.{dep}] requires registry {:?}, but the selected index is {registry:?}", manifest.version, request.registry));
            }
            add(dep, &request.version, None)?;
        }
        for (dep, dir) in &manifest.dependencies {
            crate::package::graph::catalog_path(Path::new(name), dep, dir).map_err(|e| {
                format!(
                    "{name}@{} Kamotsu.toml [dependencies.{dep}] path {dir:?}: {e}",
                    manifest.version
                )
            })?;
            add(dep, "*", Some(dir))?;
        }
        Ok(())
    }
}

#[derive(Clone)]
struct Conflict {
    message: String,
    held: bool,
}

enum Failure {
    /// A different version of a package on this branch can change its requirements.
    Conflict(Conflict),
    /// Acquisition, index integrity, or manifest identity failed. Never substitute an
    /// older release merely because the selected bytes could not be authenticated.
    Invalid(String),
}

struct Solver<'a, F> {
    index: &'a Index,
    root: &'a str,
    locked: &'a BTreeMap<String, Pin>,
    update: Option<&'a str>,
    read: F,
    // Include origin, revision and tree digest. Equal bytes at a different revision
    // still require verifying that the claimed commit supplies them.
    manifests: BTreeMap<(String, String, String, String), Manifest>,
}

impl<F: FnMut(&str, &Pin) -> Result<Manifest>> Solver<'_, F> {
    fn manifest(&mut self, name: &str, pin: &Pin) -> Result<&Manifest> {
        let key = (
            name.to_owned(),
            pin.url.clone(),
            pin.revision.clone(),
            pin.sha256.clone(),
        );
        match self.manifests.entry(key) {
            std::collections::btree_map::Entry::Occupied(e) => Ok(e.into_mut()),
            std::collections::btree_map::Entry::Vacant(e) => {
                let manifest = (self.read)(name, pin)?;
                if manifest.name != name || !names::is_version(&manifest.version) {
                    return Err(format!(
                        "registry pin for {name} contains unexpected package {}@{}",
                        manifest.name, manifest.version
                    ));
                }
                Ok(e.insert(manifest))
            }
        }
    }

    fn candidates(&mut self, name: &str) -> Result<Vec<Candidate>> {
        let mut candidates = self.index.packages.get(name).cloned().unwrap_or_default();
        let Some(pin) = self.locked.get(name) else {
            candidates.retain(|c| !c.yanked);
            return Ok(candidates);
        };
        let version = self.manifest(name, pin)?.version.clone();
        if candidates.first().is_some_and(|c| c.pin.url != pin.url) {
            return Err(format!(
                "registry origin for {name} differs from the reviewed Git origin {}",
                pin.url
            ));
        }
        match candidates.iter().find(|c| c.version == version) {
            Some(c) if &c.pin != pin => {
                return Err(format!(
                    "registry remapped previously locked {name}@{version} to a different Git pin"
                ))
            }
            Some(_) => {}
            None => candidates.push(Candidate {
                version,
                pin: pin.clone(),
                yanked: true,
            }),
        }
        candidates.retain(|c| {
            &c.pin == pin || (!c.yanked && self.update.is_none_or(|target| target == name))
        });
        sort_versions(&mut candidates);
        if self.update.is_none() {
            let position = candidates
                .iter()
                .position(|c| &c.pin == pin)
                .expect("retained lock entry");
            candidates[..=position].rotate_right(1);
        }
        Ok(candidates)
    }

    fn conflict(&self, state: &State, name: &str, candidates: &[Candidate]) -> Conflict {
        // Report the need to expand a targeted update only when the index actually
        // offers a different, eligible version for the accumulated requirements.
        let held = self.update.is_some_and(|target| target != name)
            && self.locked.contains_key(name)
            && !candidates.iter().any(|c| state.matches(name, &c.version))
            && self.index.packages.get(name).is_some_and(|entries| {
                entries
                    .iter()
                    .any(|c| !c.yanked && state.matches(name, &c.version))
            });
        Conflict {
            message: state.explain(self.root, name, candidates, held),
            held,
        }
    }

    fn choose(
        &mut self,
        mut branch: State,
        name: &str,
        candidate: &Candidate,
    ) -> std::result::Result<Solution, Failure> {
        let registry = self.index.registry.as_str();
        let dependency = name != self.root;
        let manifest = self
            .manifest(name, &candidate.pin)
            .map_err(Failure::Invalid)?;
        if manifest.version != candidate.version {
            return Err(Failure::Invalid(format!(
                "registry selected {name}@{} but its pinned manifest declares {}@{}",
                candidate.version, manifest.name, manifest.version
            )));
        }
        if dependency && manifest.library.is_none() {
            return Err(Failure::Conflict(Conflict {
                message: format!(
                    "{name}@{} is a binary package; its dependent requires a source library",
                    candidate.version
                ),
                held: false,
            }));
        }
        branch.selected.insert(name.to_owned(), candidate.clone());
        branch.expand(name, manifest, registry).map_err(|message| {
            Failure::Conflict(Conflict {
                message,
                held: false,
            })
        })?;
        // A shared dependency selected earlier may just have acquired another constraint.
        if let Some((dep, _)) = branch
            .selected
            .iter()
            .find(|(dep, c)| !branch.matches(dep, &c.version))
        {
            let available = self.candidates(dep).map_err(Failure::Invalid)?;
            return Err(Failure::Conflict(self.conflict(&branch, dep, &available)));
        }
        self.search(branch)
    }

    fn search(&mut self, state: State) -> std::result::Result<Solution, Failure> {
        let unassigned = state
            .requirements
            .keys()
            .filter(|name| !state.selected.contains_key(*name))
            .min_by_key(|name| (state.depth[*name], *name));
        let Some(name) = unassigned else {
            return Ok(state
                .selected
                .into_iter()
                .map(|(name, c)| (name, (c.version, c.pin)))
                .collect());
        };
        let candidates = self.candidates(name).map_err(Failure::Invalid)?;
        let mut first_conflict = None;
        let mut held_conflict = None;
        for candidate in candidates
            .iter()
            .filter(|c| state.matches(name, &c.version))
        {
            match self.choose(state.clone(), name, candidate) {
                Err(Failure::Conflict(conflict)) => {
                    if conflict.held && held_conflict.is_none() {
                        held_conflict = Some(conflict.clone());
                    }
                    first_conflict.get_or_insert(conflict);
                }
                Ok(_)
                    if self.update == Some(name)
                        && self.locked.get(name) == Some(&candidate.pin)
                        && held_conflict.is_some() =>
                {
                    // A compatible intermediate upgrade is fine. Falling back to exactly
                    // the starting target would conceal the required additional update.
                    return Err(Failure::Conflict(held_conflict.expect("held conflict")));
                }
                other => return other,
            }
        }
        Err(Failure::Conflict(
            held_conflict
                .or(first_conflict)
                .unwrap_or_else(|| self.conflict(&state, name, &candidates)),
        ))
    }
}

#[cfg(test)]
mod tests;
