//! A workspace selects ordinary build roots. Each one keeps its own dependency graph,
//! manifest, proof profile, package lock and output directory.

use super::{Ctx, FAILURE, SUCCESS};
use crate::report::Format;
use makoto_base::{Diagnostic, SourceMap, Span};
use serde::Deserialize;
use serde_json::json;
use std::collections::BTreeSet;
use std::path::{Path, PathBuf};

const DESCRIPTOR: &str = "Kamotsu.workspace.toml";

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Descriptor {
    workspace: Workspace,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Workspace {
    members: Vec<String>,
}

/// Validate the membership and selection before invoking any command with side effects.
fn select(root: &Path, requested: &[String]) -> Result<Vec<(String, PathBuf)>, String> {
    let path = root.join(DESCRIPTOR);
    let text = std::fs::read_to_string(&path)
        .map_err(|e| format!("cannot read {}: {e}", path.display()))?;
    let descriptor: Descriptor =
        toml::from_str(&text).map_err(|e| format!("invalid {}: {e}", path.display()))?;
    if descriptor.workspace.members.is_empty() {
        return Err(format!("{} declares no workspace members", path.display()));
    }
    let mut selected: BTreeSet<_> = requested.iter().map(String::as_str).collect();
    if selected.len() != requested.len() {
        return Err("a workspace member was selected more than once".into());
    }
    let mut declared = BTreeSet::new();
    let mut directories = BTreeSet::new();
    let mut roots = Vec::new();
    for member in descriptor.workspace.members {
        if member.is_empty() || Path::new(&member).is_absolute() {
            return Err(format!(
                "workspace member {member:?} must be a relative directory path in {}",
                path.display()
            ));
        }
        if !declared.insert(member.clone()) {
            return Err(format!(
                "workspace member {member:?} is declared twice in {}",
                path.display()
            ));
        }
        // A partial checkout may omit independent, unselected roots.
        if !requested.is_empty() && !selected.remove(member.as_str()) {
            continue;
        }
        let directory = root
            .join(&member)
            .canonicalize()
            .map_err(|e| format!("cannot open workspace member {member:?}: {e}"))?;
        if !directory.join("Kamotsu.toml").is_file()
            && !directory.join(crate::sources::LOCK_FILE).is_file()
        {
            return Err(format!(
                "workspace member {member:?} has neither Kamotsu.toml nor {} in {}",
                crate::sources::LOCK_FILE,
                directory.display()
            ));
        }
        if !directories.insert(directory.clone()) {
            return Err(format!(
                "workspace member {member:?} repeats directory {}",
                directory.display()
            ));
        }
        roots.push((member, directory));
    }
    if let Some(missing) = selected.first() {
        return Err(format!(
            "workspace member {missing:?} is absent from {}",
            path.display()
        ));
    }
    Ok(roots)
}

/// Run the command once per selected member in declaration order. Independent members
/// still run if one fails; the first unsuccessful member determines the process status.
pub fn run(ctx: &Ctx, requested: &[String], mut command: impl FnMut(&Ctx) -> i32) -> i32 {
    let roots = match select(&ctx.root, requested) {
        Ok(roots) => roots,
        Err(message) => {
            ctx.reporter.diagnostic(
                &Diagnostic::error(crate::codes::SOURCE, Span::DUMMY, message),
                &SourceMap::new(),
            );
            return FAILURE;
        }
    };
    let mut exit = SUCCESS;
    for (member, root) in roots {
        if ctx.reporter.format() == Format::Human {
            ctx.reporter
                .status("Workspace", format!("member {member} ({})", root.display()));
        } else {
            ctx.reporter.record(
                "workspace-member",
                json!({"member": member, "root": root.display().to_string(), "phase": "start"}),
            );
        }
        // Members never inherit replacements or an approved plan: both name one root.
        let mut member_ctx = Ctx::new(root, ctx.reporter);
        member_ctx.request.unreviewed = ctx.request.unreviewed;
        member_ctx.request.release_policy = ctx.request.release_policy.clone();
        member_ctx.request.reviews = ctx.request.reviews.clone();
        member_ctx.request.workspace_reviews = true;
        let status = command(&member_ctx);
        if ctx.reporter.format() == Format::Json {
            ctx.reporter.record("workspace-member", json!({"member": member, "root": member_ctx.root.display().to_string(), "phase": "finish", "exit_code": status}));
        } else if status != SUCCESS {
            ctx.reporter.status(
                "Workspace",
                format!("member {member} exited with status {status}"),
            );
        }
        if exit == SUCCESS {
            exit = status;
        }
    }
    exit
}
