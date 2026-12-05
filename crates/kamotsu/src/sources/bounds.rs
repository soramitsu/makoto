//! The bounds solve of `kamotsu test --bounds` (`kotowari/05-toolchain.md` §2.4): one fresh
//! resolution per case against the reviewed index of the active selection, through the
//! ordinary resolver with the bounds holding rule ([`Release::Bounds`]).

use super::commands::{self, Reconcile};
use super::registry::{Index, Release};
use super::{SourceLock, LOCK_FILE};
use crate::package::graph::Graph;
use makoto_base::Digest;
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

/// The active selection and the reviewed index a bounds run solves against.
pub(crate) struct Selection {
    lock: SourceLock,
    index: Index,
    file: PathBuf,
}

impl Selection {
    /// Open the index `file` for the active `lock`. It must name the lock's registry and
    /// have the lock's index digest, and `expected` too when given; every locked record
    /// must still be in it with its reviewed pin.
    pub(crate) fn open(lock: &SourceLock, file: &Path, expected: Option<Digest>) -> Result<Self, String> {
        let selection = lock
            .registry
            .as_ref()
            .ok_or_else(|| format!("{LOCK_FILE} has no registry selection, so a bounds run has no index"))?;
        let index = commands::read_index(file, expected)?;
        commands::check_registry_name(&index, selection)?;
        if index.digest != selection.index_digest {
            return Err(format!(
                "registry index digest differs from {LOCK_FILE}: expected {}, found {}; a bounds run uses the index of the active selection",
                selection.index_digest, index.digest
            ));
        }
        index.check_lock(lock)?;
        Ok(Self { lock: lock.clone(), index, file: file.to_owned() })
    }

    pub(crate) fn index_digest(&self) -> Digest {
        self.index.digest
    }

    /// Why release `version` of `name` cannot be forced as a floor, if it cannot: it must
    /// be a non-yanked release of the index, also when the active lock holds it.
    pub(crate) fn check_floor(&self, name: &str, version: &str) -> Result<(), String> {
        match self.index.listed(name, version) {
            Some(false) => Ok(()),
            Some(true) => Err(format!("floor {name}@{version} is yanked")),
            None => Err(format!("floor {name}@{version} is not in the index")),
        }
    }

    /// Solve one case with `pins`: its floors and the operator pins. `editable` is the frozen
    /// editable closure of a format 3 root. Nothing is fetched over the network; a release
    /// absent from the object store comes from the local Git checkout beside the index file.
    pub(crate) fn solve(
        &self,
        control: &Path,
        editable: Option<&Graph>,
        pins: &BTreeMap<String, String>,
    ) -> Result<SourceLock, String> {
        let solved = if self.lock.is_editable() {
            let graph = editable.ok_or("a format 3 root needs its editable closure")?;
            let update = Reconcile { old: &self.lock, release: Release::Bounds, apply: None };
            commands::resolve_editable(control, &self.file, &self.index, graph, pins, Some(update), false)
        } else {
            let selection = self.lock.registry.as_ref().expect("opened with a registry selection");
            commands::resolve_registry(
                control,
                &self.file,
                &self.index,
                &self.lock.root,
                &selection.root_requirement,
                Some((&self.lock, Release::Bounds)),
                pins,
                false,
            )
        };
        solved.map(|(lock, _)| lock)
    }
}
