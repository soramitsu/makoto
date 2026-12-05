//! `kamotsu explain <obligation-id>`: the obligation's claim in source terms and in the logic,
//! the facts in scope, and its provenance and status as the lock records them. `explain`
//! replays nothing: the recorded status is what `kamotsu prove` last established.
//!
//! `kamotsu explain K0008` and `kamotsu explain K0009` explain the two R14 refusals without
//! loading the package.

use super::{Ctx, FAILURE, SUCCESS};
use crate::codes;
use makoto_base::{Diagnostic, FileId, Span};
use serde_json::json;

pub fn run(ctx: &Ctx, id: &str) -> i32 {
    let r = ctx.reporter;
    if let Some(text) = code(id) {
        r.text(text);
        r.record("explain", json!({ "id": id, "explanation": text }));
        return SUCCESS;
    }
    let Some(pkg) = ctx.load() else { return FAILURE };
    let mut g = match crate::prove::generate_goals(&pkg) {
        Ok(g) => g,
        Err(d) => {
            ctx.diags(&d, &pkg.map);
            return FAILURE;
        }
    };
    let Some(text) = ukehi::explain(pkg.program(), &g.obligations, &g.bundle, id, Some(&pkg.map)) else {
        r.diagnostic(&Diagnostic::error(codes::UNKNOWN_OBLIGATION, Span::DUMMY, format!("`{id}` is not an obligation of this package")).with_note("`kamotsu prove` lists every obligation"), &pkg.map);
        return FAILURE;
    };
    let goal = g.bundle.goal(id).map(|x| x.digest);
    let profile = crate::proof_profile::Profile::for_package(&pkg, None);
    let lock = pkg.snapshot.lock().and_then(|b| ofuda::Lock::parse(&String::from_utf8_lossy(b), FileId(u32::MAX)).ok());
    let recorded = lock.as_ref().and_then(|l| l.get(id).cloned());
    let status = match (&recorded, goal) {
        (Some(e), Some(gd)) if e.goal == gd => match &e.proof {
            Some(p) => format!("the lock records a proof by {p} for this goal (explain replays nothing; `kamotsu prove` re-checks)"),
            None => "the lock records no accepted proof for this goal: open".to_string(),
        },
        (Some(_), _) => "the lock entry was written for a different goal: stale; run `kamotsu prove`".to_string(),
        (None, _) => "not in the lock; run `kamotsu prove`".to_string(),
    };
    let scripts = match profile {
        crate::proof_profile::Profile::Linear => Ok(()),
        crate::proof_profile::Profile::Lean => crate::prove::load_scripts(&pkg, &mut g, true),
    };
    let provenance = match scripts {
        Err(errors) => format!("Lean proof script index unavailable: {}", errors.iter().map(|d| d.message.as_str()).collect::<Vec<_>>().join(", ")),
        Ok(()) => match profile.plans(&pkg, &g).into_iter().find(|p| p.id == id) {
            Some(p) => match p.file {
                Some(f) => format!("script in {f}{}", if p.stale.is_some() { " (stale)" } else { "" }),
                None if profile == crate::proof_profile::Profile::Linear => format!("native proof search ({})", p.proof),
                None => format!("no committed script; attempted with `{}` (portfolio {})", p.script, crate::identity::PORTFOLIO),
            },
            None => String::new(),
        },
    };
    r.text(format!("{text}  status: {status}\n  provenance: {provenance}\n"));
    r.record("explain", json!({ "id": id, "goal": goal.map(|d| d.to_string()), "status": status, "provenance": provenance }));
    SUCCESS
}

/// The explanation of a Kamotsu diagnostic code that has one (`kotowari/05-toolchain.md` §3.2).
fn code(id: &str) -> Option<&'static str> {
    match id {
        codes::UNDECLARED_REFERENCE => Some(
            "K0008: undeclared reference (R14)\n\
             A package with `[package] strict_dependencies = true` named, in its own source, an item\n\
             owned by a package that its [dependencies] do not declare: through `use`, a qualified\n\
             path, an imported name or `mod name;`. The package is linked only through another\n\
             dependency, so a change to that dependency could remove it. Selecting a field or a\n\
             variant of a value, and types the checker infers, are not references.\n\
             Remedy: add the owner to [dependencies] in the manifest the message names.\n\
             `kamotsu check --strict-dependencies` measures this over the whole graph.\n",
        ),
        codes::PRIVATE_EXPOSURE => Some(
            "K0009: private exposure (R14)\n\
             The public surface of a package with `[package] strict_dependencies = true` mentions an\n\
             item owned by a package it does not declare with `visibility = \"public\"`. The surface is\n\
             every spec file, the declaration of every `pub` item (signatures, contracts, fields,\n\
             variants, alias targets, refinement predicates, constant types and initializers,\n\
             specification bodies), and the package's own definitions reached from them. Function\n\
             bodies, lemma proof steps and implementation-file examples are not part of it.\n\
             Remedy: declare the owner with `visibility = \"public\"`, or take the item out of the\n\
             public declaration. The message gives the route through aliases and definitions.\n",
        ),
        // -- `test --bounds` (milestone 8, package B) --
        codes::BOUNDS_FLOOR => Some(
            "K0508: no usable floor (`kamotsu test --bounds`)\n\
             A floor is the inclusive declared stable endpoint of a direct registry range of the\n\
             root: `^`, `~`, `=`, `>=`, a bare version or a numeric-prefix wildcard contribute their\n\
             version with omitted components zero; `*`, upper bounds, strict `>` and prerelease\n\
             endpoints contribute nothing; a comma conjunction takes its greatest endpoint, which\n\
             must satisfy the whole range. The floor must also be a non-yanked release of the\n\
             index, even when the active lock holds it. A note names the yanked or absent release.\n\
             Remedy: declare the oldest release the root supports with an inclusive lower bound,\n\
             such as `^1.2` or `>=1.2, <2`, naming a release the index publishes.\n",
        ),
        codes::BOUNDS_RESOLVE => Some(
            "K0509: bounds case without a selection (`kamotsu test --bounds`)\n\
             The fresh solve of a case found no selection: its floors and every --pin are exact,\n\
             a pinned root keeps its version and Git pin, and a package that a path declaration\n\
             reaches, and neither a root range nor a pin does, keeps its starting binding, also\n\
             when a range from another package reaches it too. A package such a path reaches\n\
             without a starting binding needs --pin NAME=VERSION. A yanked release stays only\n\
             where the case holds it. The case also fails when a release cannot be acquired (as\n\
             for `fetch`, for example without a Git executable), or when its lock file under\n\
             target/kamotsu/bounds/v1/ exists with different bytes or cannot be written.\n\
             Remedy: widen or correct the ranges the message names, add --pin, or remove the\n\
             stale case directory.\n",
        ),
        codes::BOUNDS_CASE => Some(
            "K0510: bounds case failed (`kamotsu test --bounds`)\n\
             The case resolved, and then the package did not compile, the compiler did not admit\n\
             it (an open proof, an assumption, a policy), or a test or example failed. The\n\
             diagnostics before this one give the cause. A case with a selection keeps its lock\n\
             file for reproduction; a root without a source lock has none, and its record gives\n\
             null `lock` and `lock_path`. Neither active lock was changed.\n\
             Remedy: raise the floor of the range to a release the root works with, or make the\n\
             root work with the floor.\n",
        ),
        // -- end `test --bounds` --
        // -- `compat` (milestone 8, package C) --
        codes::COMPAT_INPUT => Some(
            "K0010: cannot freeze compatibility input\n\
             OLD and NEW must be local source directories whose complete selected closures\n\
             pass the front end independently. A registry edge needs a captured selection.\n\
             --subject NAME selects a pinned package present in both inputs. Check the\n\
             side, logical source location and underlying error in the diagnostic.\n",
        ),
        codes::COMPAT_NAME => Some(
            "K0011: compatibility inputs name different packages\n\
             The directional claim compares two releases or edits of one package. Use two\n\
             roots with the same manifest name, or select their common pinned subject.\n",
        ),
        codes::COMPAT_BREAK => Some(
            "K0209: checked compatibility break\n\
             NEW removes an OLD source commitment. The certificate gives either a\n\
             reproducible structural difference or a closed, independently replayed\n\
             counterexample to a public preservation obligation. Replay record.json\n\
             with the same ordered --from and --to inputs to check the finding.\n",
        ),
        codes::COMPAT_UNKNOWN => Some(
            "K0210: compatibility unknown\n\
             The open record names a qualification, correspondence or proof the native\n\
             profile could not establish. A bounded search can also exhaust its candidates.\n\
             Unknown issues no certificate and grants no approval.\n",
        ),
        codes::COMPAT_CERTIFICATE => Some(
            "K0211: compatibility certificate rejected\n\
             Check the oriented closures, the installed toolchain, record.json's canonical\n\
             bytes and the complete evidence directory. The verifier reconstructs every\n\
             required row and independently checks its proof. Conflicting valid verdicts\n\
             for one pair also refuse a certified label.\n",
        ),
        // -- end `compat` --
        // -- update policy (milestone 8, package D) --
        codes::UPDATE_NOT_CERTIFIED => Some(
            "K0012: update requires certified compatibility (`kamotsu update --apply`)\n\
             The consuming root's Kotowari.toml has `[updates] require_certified = true`, so every\n\
             package whose pin or version the proposal changes must be labeled certified\n\
             compatible: a valid compatibility certificate for exactly its old and new closures\n\
             replays and says `compatible`. This one is unchecked (no valid certificate for that\n\
             pair, or no earlier closure to compare) or certified incompatible. The preview still\n\
             shows the proposal, with `apply_allowed: false`. The diagnostic points at the\n\
             deciding `require_certified` in the root's Kotowari.toml. Nothing was installed:\n\
             both locks are byte for byte as they were. Sources fetched to compute the proposal\n\
             stay in the content-addressed object store, exactly as after a preview, and no lock\n\
             names them.\n\
             Remedy: certify the pair of closure identities the preview names with\n\
             `kamotsu compat --from OLD --to NEW --subject NAME`, preview again and apply the new\n\
             digest; or choose another release.\n",
        ),
        // -- end update policy --
        _ => None,
    }
}
