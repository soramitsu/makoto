//! A2 §7 paths, header syntax, package-wide duplicate/orphan checks and script digests.
//! Stale entries stay available to the producer. Kamotsu owns rewriting a stale header.
use crate::error;
use makoto_base::{digest, Diagnostic, Digest, DigestKind};
use std::collections::BTreeMap;

fn identifier(s: &str) -> bool {
    let mut bytes = s.bytes();
    bytes
        .next()
        .is_some_and(|b| b.is_ascii_alphabetic() || b == b'_')
        && bytes.all(|b| b.is_ascii_alphanumeric() || b == b'_')
}
fn decimal(s: &str, zero_ok: bool) -> bool {
    (zero_ok && s == "0")
        || (!s.is_empty() && !s.starts_with('0') && s.bytes().all(|b| b.is_ascii_digit()))
}
pub(crate) fn valid_id(id: &str) -> bool {
    let Some((item, site)) = id.split_once('#') else {
        return false;
    };
    let Some((module, item)) = item.rsplit_once("::") else {
        return false;
    };
    if !module.split("::").all(identifier)
        || !(identifier(item)
            || item
                .strip_prefix("@example")
                .is_some_and(|n| decimal(n, false)))
    {
        return false;
    }
    let mut parts = site.split('.');
    let (Some(site), Some(class), Some(n), None) =
        (parts.next(), parts.next(), parts.next(), parts.next())
    else {
        return false;
    };
    (site == "d" || site.strip_prefix('s').is_some_and(|n| decimal(n, true)))
        && matches!(
            class,
            "bounds"
                | "overflow"
                | "div_zero"
                | "shift"
                | "unreachable"
                | "precondition"
                | "postcondition"
                | "invariant_entry"
                | "invariant_preserved"
                | "refinement"
                | "assert"
                | "lemma"
                | "termination"
                | "spec_wf"
                | "example"
        )
        && decimal(n, false)
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProofScript {
    pub goal_id: String,
    pub recorded_goal: Digest,
    pub script: String,
    pub script_digest: Digest,
}

#[derive(Default, Debug)]
pub struct ProofScripts(BTreeMap<String, ProofScript>);

impl ProofScripts {
    pub fn get(&self, id: &str) -> Option<&ProofScript> {
        self.0.get(id)
    }

    /// Add the UTF-8 contents of proofs/<module>/<item>.proof atomically. The caller
    /// inventories the package's regular files. `goals` is the regenerated goal list.
    pub fn add_file(
        &mut self,
        module: &str,
        item: &str,
        text: &str,
        goals: &[(String, Digest)],
    ) -> Result<(), Diagnostic> {
        let fail = |message| error("W0010", message);
        let normalized = text.replace("\r\n", "\n");
        if normalized.contains('\r') {
            return Err(fail("bare carriage return in proof-script file"));
        }
        let mut entries = BTreeMap::new();
        let mut header = None;
        let mut lines = Vec::new();
        let mut finish =
            |header: Option<(&str, Digest)>, lines: &mut Vec<&str>| -> Result<(), Diagnostic> {
                if let Some((id, recorded_goal)) = header {
                    while lines
                        .last()
                        .is_some_and(|l| l.bytes().all(|c| matches!(c, b' ' | b'\t')))
                    {
                        lines.pop();
                    }
                    let script = lines.join("\n");
                    let script_digest = digest(DigestKind::Script, script.as_bytes());
                    let entry = ProofScript {
                        goal_id: id.into(),
                        recorded_goal,
                        script,
                        script_digest,
                    };
                    if self.0.contains_key(id) || entries.insert(id.to_owned(), entry).is_some() {
                        return Err(fail("duplicate proof-script header"));
                    }
                }
                lines.clear();
                Ok(())
            };
        for line in normalized.split('\n') {
            if line.starts_with("-- @goal") {
                finish(header.take(), &mut lines)?;
                let (id, hash) = line
                    .strip_prefix("-- @goal ")
                    .and_then(|s| s.split_once(' '))
                    .ok_or_else(|| fail("malformed proof-script header"))?;
                if !valid_id(id) {
                    return Err(fail("malformed obligation ID"));
                }
                if id.split_once('#').map(|p| p.0) != Some(format!("{module}::{item}").as_str())
                    || !goals.iter().any(|(g, _)| g == id)
                {
                    return Err(fail("orphan proof-script header"));
                }
                header = Some((id, hash.parse().map_err(|_| fail("malformed goal digest"))?));
            } else if header.is_some() {
                lines.push(line);
            } else if !line.trim_matches([' ', '\t']).is_empty()
                && !line.trim_start_matches([' ', '\t']).starts_with("--")
            {
                return Err(fail("unexpected content before first proof-script header"));
            }
        }
        finish(header, &mut lines)?;
        self.0.extend(entries);
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn normalize_and_preserve_stale_headers() {
        let old = digest(DigestKind::Goal, b"old");
        let current = digest(DigestKind::Goal, b"new");
        let id = "main::@example2#d.example.1";
        let goals = vec![(id.to_owned(), current)];
        let mut entries = ProofScripts::default();
        entries
            .add_file(
                "main",
                "@example2",
                &format!(
                    "  -- heading\r\n\r\n-- @goal {id} {old}\r\nintro x  \r\n\tdecide\r\n \t\r\n"
                ),
                &goals,
            )
            .unwrap();
        let entry = entries.get(id).unwrap();
        assert_eq!(entry.script, "intro x  \n\tdecide");
        assert_eq!(
            entry.script_digest,
            digest(DigestKind::Script, b"intro x  \n\tdecide")
        );
        assert_eq!(entry.recorded_goal, old);
        assert_ne!(entry.recorded_goal, current);
        assert!(entries
            .add_file(
                "main",
                "@example2",
                &format!("-- @goal {id} {current}"),
                &goals
            )
            .is_err());
        assert_eq!(entries.get(id).unwrap().recorded_goal, old);
    }

    #[test]
    fn bad_headers_and_orphans_do_not_partially_populate_the_inventory() {
        let h = digest(DigestKind::Goal, b"x");
        let id = "main::f#s0.bounds.1";
        let goals = vec![(id.into(), h)];
        let valid = format!("-- @goal {id} {h}\ndecide\n");
        for text in [
            format!("{valid}-- @goal {id} {h}"),
            format!("{valid}-- @goalbad"),
            format!("by\n{valid}"),
            format!("-- @goal {id}  {h}"),
            format!("-- @goal {id} {h} "),
            format!("-- @goal main::g#s0.bounds.1 {h}"),
            format!("-- @goal main::f#s1.bounds.1 {h}"),
            format!("-- @goal main::f#s0.bounds.0 {h}"),
            format!("-- @goal main::f#s00.bounds.1 {h}"),
            format!("-- @goal {id} SHA256:bad"),
            format!("\r{valid}"),
        ] {
            let mut entries = ProofScripts::default();
            assert_eq!(
                entries
                    .add_file("main", "f", &text, &goals)
                    .unwrap_err()
                    .code,
                "W0010"
            );
            assert!(entries.get(id).is_none());
        }
    }
}
