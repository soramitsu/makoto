//! Opt-in source locks select exact, verified Git objects for an entire package graph.

pub mod bundle;
pub mod commands;
mod lock;
pub(crate) mod objects;
mod registry;

pub(crate) use lock::{RegistrySelection, SourceLock};

pub(crate) const LOCK_FILE: &str = "Kamotsu.sources.lock";

/// Both a local acquisition directory and a relocated bundle own their object collection.
pub(crate) fn store(control: &std::path::Path) -> std::path::PathBuf {
    control.join("objects")
}
