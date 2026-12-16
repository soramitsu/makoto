//! Per-generic observations for proof-coverage (ch. 05 §11.10). Count all
//! monomorphised bodies, including ones with no obligations. Coverage always
//! searches from scratch. Its worker timings never enter evidence or cache keys.
use crate::{codes, commands::Ctx, Format, Package};
use makoto_base::{Diagnostic, Span};
use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::time::Duration;

#[derive(Default)]
pub(super) struct InstanceReport(BTreeMap<String, Work>);

struct Work {
    span: Span,
    instances: usize,
    searches: usize,
    replays: usize,
    replayed: usize,
    elapsed: Duration,
}

// Core instance names end in a balanced argument list. The module name or
// receiver can contain other separators, and an argument can itself be generic.
fn template(item: &str) -> Option<&str> {
    let mut depth = 0;
    for (offset, ch) in item.strip_suffix('>')?.char_indices().rev() {
        match ch {
            '>' => depth += 1,
            '<' if depth == 0 => return Some(&item[..offset]),
            '<' => depth -= 1,
            _ => {}
        }
    }
    None
}

impl InstanceReport {
    pub(super) fn new(pkg: &Package) -> Self {
        let mut report = Self::default();
        let p = pkg.program();
        let items = p
            .fns
            .iter()
            .filter(|f| f.intrinsic.is_none())
            .map(|f| (&f.name, f.span))
            .chain(p.spec_fns.iter().map(|f| (&f.name, f.span)))
            .chain(p.lemmas.iter().map(|l| (&l.name, l.span)));
        for (item, span) in items {
            if let Some(name) = template(&item.name) {
                let key = format!("{}::{name}", item.module);
                let row = report.0.entry(key).or_insert(Work {
                    span,
                    instances: 0,
                    searches: 0,
                    replays: 0,
                    replayed: 0,
                    elapsed: Duration::ZERO,
                });
                row.instances += 1;
            }
        }
        report
    }

    pub(super) fn record(&mut self, item: &str, accepted: bool, replays: usize, elapsed: Duration) {
        if let Some(row) = template(item).and_then(|name| self.0.get_mut(name)) {
            row.searches += 1;
            row.replays += replays;
            row.replayed += usize::from(accepted);
            row.elapsed += elapsed;
        }
    }

    pub(super) fn emit(self, ctx: &Ctx, pkg: &Package) -> Vec<Value> {
        let mut rows = Vec::new();
        for (item, work) in self.0 {
            let Work {
                span,
                instances,
                searches,
                replays,
                replayed,
                elapsed,
            } = work;
            if instances > 32 {
                ctx.reporter.diagnostic(
                    &Diagnostic::warning(
                        codes::MANY_INSTANCES,
                        span,
                        format!("generic item `{item}` has {instances} instances, which may increase proof time"),
                    ),
                    &pkg.map,
                );
            }
            let elapsed_us = u64::try_from(elapsed.as_micros()).unwrap_or(u64::MAX);
            if ctx.reporter.format() == Format::Human {
                ctx.reporter.status(
                    "Kamotsu",
                    format!(
                        "{item}  instances {instances}  searches {searches}  replays {replays}  closed {replayed}/{searches}  worker time {elapsed_us} µs"
                    ),
                );
            }
            rows.push(json!({
                "item": item, "instance_count": instances, "searches": searches,
                "replays": replays, "replayed": replayed, "open": searches - replayed,
                "elapsed_us": elapsed_us,
            }));
        }
        rows
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn nested_types_do_not_split_or_merge_distinct_templates() {
        assert_eq!(
            template("m::pass<Vec<Option<p::Entry>>,3>"),
            Some("m::pass")
        );
        assert_eq!(template("m::Box<u8>::map<u16>"), Some("m::Box<u8>::map"));
        assert_eq!(template("m::<m::Key as sort::Ord>::cmp"), None);
        assert_eq!(template("m::pass<u8>::{closure#0}"), None);
    }
}
