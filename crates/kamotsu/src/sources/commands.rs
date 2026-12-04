//! Explicit acquisition and changes to the exact source pins for one root.
use super::{objects, store, SourceLock, LOCK_FILE};
use crate::commands::{Ctx, FAILURE, SUCCESS};
use crate::package::{graph::Graph, plan::source_digest};
use crate::report::Format;
use makoto_base::{digest, to_canonical, Diagnostic, DigestKind, SourceMap, Span};
use serde::Serialize;
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::Write;
use std::path::Path;

pub(super) fn result(ctx: &Ctx, result: Result<(), String>) -> i32 {
    match result {
        Ok(()) => SUCCESS,
        Err(message) => {
            ctx.reporter.diagnostic(
                &Diagnostic::error(crate::codes::SOURCE, Span::DUMMY, message),
                &SourceMap::new(),
            );
            FAILURE
        }
    }
}

/// Only the compare-and-swap is serialized. Everything the new lock refers to has already
/// been verified and published to the immutable object store before this point.
fn install(
    control: &Path,
    previous: Option<&SourceLock>,
    proposed: &SourceLock,
) -> Result<(), String> {
    let guard = fs::File::open(control)
        .map_err(|e| format!("cannot open source control directory: {e}"))?;
    guard
        .lock()
        .map_err(|e| format!("cannot lock {}: {e}", control.display()))?;
    let path = control.join(LOCK_FILE);
    let current = SourceLock::read_optional(control)?;
    if current.as_ref() != previous {
        return Err(format!(
            "{LOCK_FILE} changed during acquisition; review the current pins and retry"
        ));
    }
    if current.as_ref() != Some(proposed) {
        // A private staging directory prevents name collisions with package inputs or a
        // stale temporary file. Renaming within the same filesystem is atomic for readers.
        let stage = crate::native::WorkDir::create(control).map_err(|e| e.to_string())?;
        let staged = stage.path().join(LOCK_FILE);
        let bytes = proposed.bytes()?;
        let mut file = fs::File::create_new(&staged).map_err(|e| e.to_string())?;
        file.write_all(&bytes)
            .and_then(|_| file.sync_all())
            .and_then(|_| fs::rename(&staged, &path))
            .map_err(|e| format!("cannot publish {}: {e}", path.display()))?;
    }
    Ok(())
}

fn acquire(
    new_pin: bool,
    control: &Path,
    catalog: Option<&Path>,
    name: &str,
    pin: &objects::Pin,
    online: bool,
) -> Result<objects::Object, String> {
    let checkout = catalog.and_then(Path::parent).map(|dir| dir.join(name));
    let fetch = if new_pin {
        objects::fetch_new
    } else {
        objects::fetch
    };
    fetch(&store(control), name, pin, checkout.as_deref(), online)
}

pub fn fetch(ctx: &Ctx, catalog: Option<&Path>, root: Option<&str>, online: bool) -> i32 {
    result(ctx, fetch_pins(ctx, catalog, root, online))
}

fn fetch_pins(
    ctx: &Ctx,
    catalog: Option<&Path>,
    root: Option<&str>,
    online: bool,
) -> Result<(), String> {
    let control = &ctx.root;
    if !control.is_dir() {
        return Err(format!(
            "source control directory {} does not exist",
            control.display()
        ));
    }
    let pins = catalog.map(objects::catalog).transpose()?;
    let (lock, initial) = match SourceLock::read_optional(control)? {
        Some(lock) => {
            if root.is_some_and(|name| name != lock.root) {
                return Err(format!("{LOCK_FILE} selects root `{}`", lock.root));
            }
            for (name, pin) in &lock.packages {
                if pins
                    .as_ref()
                    .and_then(|p| p.get(name))
                    .is_some_and(|p| p != pin)
                {
                    return Err(format!("catalog pin for `{name}` differs from {LOCK_FILE}; preview the change with `kamotsu update {name} --preview`"));
                }
            }
            for (name, pin) in &lock.packages {
                acquire(false, control, catalog, name, pin, online)?;
            }
            (lock, false)
        }
        None => {
            if control.join("Kamotsu.toml").symlink_metadata().is_ok() {
                return Err(format!("{} contains an editable Kamotsu.toml; choose a separate directory for exact sources", control.display()));
            }
            let pins = pins.ok_or_else(|| {
                format!("initial fetch requires --catalog and --root to create {LOCK_FILE}")
            })?;
            let root =
                root.ok_or_else(|| format!("initial fetch requires --root to create {LOCK_FILE}"))?;
            let lock = SourceLock::resolve(root, |name| {
                let pin = pins
                    .get(name)
                    .ok_or_else(|| format!("catalog lacks required package `{name}`"))?;
                let object = acquire(true, control, catalog, name, pin, online)?;
                Ok((pin.clone(), object.node(name)?))
            })?;
            (lock, true)
        }
    };
    lock.graph(&store(control), control)?;
    install(control, (!initial).then_some(&lock), &lock)?;
    ctx.reporter.status(
        "Kamotsu",
        format!(
            "verified {} exact sources for {} ({})",
            lock.packages.len(),
            lock.root,
            lock.digest()?
        ),
    );
    ctx.reporter.record(
        "fetch",
        json!({"root":lock.root,"packages":lock.packages,"source_lock":lock.digest()?}),
    );
    Ok(())
}

#[derive(Serialize)]
struct Change<'a, T> {
    package: &'a str,
    old: Option<&'a T>,
    new: Option<&'a T>,
}

fn changes<'a, T: PartialEq>(
    old: &'a BTreeMap<String, T>,
    new: &'a BTreeMap<String, T>,
) -> Vec<Change<'a, T>> {
    old.keys()
        .chain(new.keys())
        .collect::<BTreeSet<_>>()
        .into_iter()
        .filter_map(|name| {
            let previous = old.get(name);
            let current = new.get(name);
            (previous != current).then_some(Change {
                package: name,
                old: previous,
                new: current,
            })
        })
        .collect()
}

/// Report changed declarations individually, including both sides of a changed requested path.
fn edge_changes(old: &SourceLock, new: &SourceLock) -> Vec<Value> {
    let mut diff = Vec::new();
    for parent in old
        .edges
        .keys()
        .chain(new.edges.keys())
        .collect::<BTreeSet<_>>()
    {
        let empty = BTreeMap::new();
        let old = old.edges.get(parent).unwrap_or(&empty);
        let new = new.edges.get(parent).unwrap_or(&empty);
        for change in changes(old, new) {
            diff.push(json!({"from":parent,"to":change.package,"old":change.old,"new":change.new}));
        }
    }
    diff
}

fn graph_values(
    graph: &Graph,
    value: impl Fn(&crate::package::graph::Node) -> Value,
) -> BTreeMap<String, Value> {
    graph
        .nodes
        .iter()
        .map(|(name, node)| (name.clone(), value(node)))
        .collect()
}

fn proposal(
    package: &str,
    old: &SourceLock,
    new: &SourceLock,
    before: &Graph,
    after: &Graph,
) -> Result<Value, String> {
    let policy = |g| graph_values(g, |n| n.policy.to_json());
    let capabilities = |g| {
        graph_values(g, |n| {
            json!(n
                .manifest
                .capabilities
                .iter()
                .map(|c| c.as_str())
                .collect::<Vec<_>>())
        })
    };
    let source = |g| graph_values(g, |n| json!(source_digest(n)));
    Ok(json!({
        "package":package, "root":old.root, "affected_roots":[old.root],
        "starting_lock":old.digest()?, "proposed_lock":new.digest()?,
        "pins":changes(&old.packages,&new.packages), "edges":edge_changes(old,new),
        "source_snapshots":changes(&source(before),&source(after)),
        "policies":changes(&policy(before),&policy(after)),
        "capabilities":changes(&capabilities(before),&capabilities(after)),
        "proof_impact":"pending",
    }))
}

pub fn update(ctx: &Ctx, package: &str, catalog: &Path, apply: Option<&str>, online: bool) -> i32 {
    result(ctx, update_pin(ctx, package, catalog, apply, online))
}

fn update_pin(
    ctx: &Ctx,
    package: &str,
    catalog: &Path,
    apply: Option<&str>,
    online: bool,
) -> Result<(), String> {
    let control = &ctx.root;
    let old = SourceLock::read_optional(control)?
        .ok_or_else(|| format!("no {LOCK_FILE} for {}; run fetch first", control.display()))?;
    if !old.packages.contains_key(package) {
        return Err(format!(
            "package `{package}` is outside the source closure of `{}`",
            old.root
        ));
    }
    let proposed = objects::catalog(catalog)?;
    let target = proposed
        .get(package)
        .ok_or_else(|| format!("no proposed pin for `{package}` in {}", catalog.display()))?;
    let location = store(control);
    // A newly checked-out control directory can contain its lock before any objects.
    // Refill the reviewed side from its own pins, even when the catalog proposes a newer revision.
    for (name, pin) in &old.packages {
        if !location
            .join(&pin.sha256)
            .try_exists()
            .map_err(|e| e.to_string())?
        {
            acquire(false, control, Some(catalog), name, pin, online)?;
        }
    }
    let before = old.graph(&location, control)?;
    let new = SourceLock::resolve(&old.root, |name| {
        // Pin every unrelated existing dependency to its reviewed version. Only consult the
        // proposal catalog for the named target and dependencies newly introduced by it.
        let pin = if name == package {
            target
        } else {
            old.packages
                .get(name)
                .or_else(|| proposed.get(name))
                .ok_or_else(|| format!("catalog lacks newly required dependency `{name}`"))?
        };
        let object = acquire(
            old.packages.get(name) != Some(pin),
            control,
            Some(catalog),
            name,
            pin,
            online,
        )?;
        Ok((pin.clone(), object.node(name)?))
    })?;
    let after = new.graph(&location, control)?;
    let mut review = proposal(package, &old, &new, &before, &after)?;
    let canonical =
        to_canonical(&json!(["makoto.source-update.v1", review])).map_err(|e| e.to_string())?;
    let id = digest(DigestKind::Source, canonical.as_bytes()).to_string();
    if let Some(expected) = apply {
        if expected != id {
            return Err(format!("update proposal differs from reviewed digest {expected}; current proposal is {id}; run --preview again"));
        }
        install(control, Some(&old), &new)?;
    }
    review["proposal_digest"] = json!(id);
    review["applied"] = json!(apply.is_some());
    if ctx.reporter.format() == Format::Human {
        let operation = if apply.is_some() {
            "Applied"
        } else {
            "Preview"
        };
        ctx.reporter.text(format!(
            "{operation} update of {package} for {}\n",
            old.root
        ));
        ctx.reporter.text(format!(
            "Starting lock {}\nProposed lock {}\n",
            old.digest()?,
            new.digest()?
        ));
        for (field, title) in [
            ("pins", "Pin"),
            ("edges", "Dependency"),
            ("source_snapshots", "Package sources"),
            ("policies", "Policy"),
            ("capabilities", "Capabilities"),
        ] {
            for change in review[field].as_array().expect("proposal change list") {
                let subject = if field == "edges" {
                    format!(
                        "{} → {}",
                        change["from"].as_str().unwrap_or_default(),
                        change["to"].as_str().unwrap_or_default()
                    )
                } else {
                    change["package"].as_str().unwrap_or_default().to_owned()
                };
                ctx.reporter.text(format!(
                    "{title} {subject}  {} → {}\n",
                    change["old"], change["new"]
                ));
            }
        }
        ctx.reporter.text(format!(
            "Proof impact pending goal regeneration.\nProposal {id}\n"
        ));
    } else {
        ctx.reporter.record("update", review);
    }
    Ok(())
}
