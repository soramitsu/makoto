//! Producer-only content keys (D-202). The canonical statement already includes
//! instantiated lemma premises and conclusions. Add just the declarations that
//! statement reaches, without changing Ukehi's package-wide goal digest.

use crate::{native_proof::PackageVersion, prove::Generated};
use makoto_base::{digest, to_canonical, Digest, DigestKind};
use serde_json::json;
use std::collections::{BTreeMap, BTreeSet};

pub(crate) struct Keys<'a> {
    toolchain: Digest,
    version: PackageVersion,
    bundle: &'a ukehi::LeanBundle,
    declarations: Option<BTreeMap<&'a str, Digest>>,
}

impl<'a> Keys<'a> {
    pub(crate) fn new(toolchain: Digest, generated: &'a Generated) -> Self {
        Self {
            toolchain,
            version: PackageVersion::of(generated),
            bundle: &generated.bundle,
            declarations: index(&generated.bundle.defs),
        }
    }

    pub(crate) fn for_goal(&self, i: usize) -> Digest {
        let statement = &self.bundle.goal_names[i].statement;
        // On an unfamiliar declaration or reference keep every definition in
        // the key. A cache lookup is only a hint even when indexing succeeds.
        let definitions = self
            .declarations
            .as_ref()
            .and_then(|decls| dependencies(statement, decls, &BTreeSet::new()))
            .unwrap_or(self.bundle.definitions_digest);
        let local = ukehi::goal_digest_with(
            self.bundle.rules,
            &self.bundle.prelude_digest,
            &definitions,
            statement,
        );
        key(self.toolchain, self.version, local)
    }
}

fn key(toolchain: Digest, version: PackageVersion, local: Digest) -> Digest {
    let fields = json!([
        "makoto.witness-key.v2",
        toolchain,
        version.profile(),
        version.portfolio(),
        local
    ]);
    digest(
        DigestKind::Tool,
        to_canonical(&fields)
            .expect("canonical witness key")
            .as_bytes(),
    )
}

/// Ukehi emits dependency-ready, blank-line-separated declarations (A1 §1).
/// Every named carrier, constructor, spec call and projector in a statement
/// or body is qualified as MakotoPkg.m_module.name, possibly with a suffix
/// such as .v_Variant. A payload enum's tag and projectors share its block.
/// No source files, user scripts or elaborated Lean enter this index.
fn index(defs: &str) -> Option<BTreeMap<&str, Digest>> {
    let (_, blocks) = defs.split_once("noncomputable section\n\n")?;
    let blocks = blocks.strip_suffix("end\nend MakotoPkg\n")?;
    let mut decls = BTreeMap::new();
    for block in blocks.split_terminator("\n\n") {
        let names: BTreeSet<_> = block
            .lines()
            .filter_map(|line| {
                let (keyword, rest) = line.split_once(' ')?;
                matches!(keyword, "structure" | "inductive" | "def")
                    .then(|| rest.split_whitespace().next())?
            })
            .collect();
        if names.is_empty() {
            return None;
        }
        // A recursive declaration's self-call is already in its own text.
        let deps = dependencies(block, &decls, &names)?;
        let hash = ukehi::definitions_digest(&format!("{deps}\n{block}"));
        for name in names {
            if decls.insert(name, hash).is_some() {
                return None;
            }
        }
    }
    Some(decls)
}

fn dependencies(
    text: &str,
    decls: &BTreeMap<&str, Digest>,
    local: &BTreeSet<&str>,
) -> Option<Digest> {
    let mut hashes = BTreeSet::new();
    for reference in text.split("MakotoPkg.").skip(1) {
        let (module, symbol) = reference.split_once('.')?;
        let len = symbol
            .bytes()
            .take_while(|b| b.is_ascii_alphanumeric() || *b == b'_')
            .count();
        let name = &reference[..module.len() + 1 + len];
        if !local.contains(name) {
            hashes.insert(*decls.get(name)?);
        }
    }
    let bytes: Vec<_> = hashes.into_iter().flat_map(|hash| hash.0).collect();
    Some(digest(DigestKind::Definitions, &bytes))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn keys_bind_toolchain_profile_and_local_goal() {
        use crate::native_proof::Version;
        let a = Digest([1; 32]);
        let b = Digest([2; 32]);
        let original = key(a, Version::V3.into(), a);
        assert_ne!(original, key(b, Version::V3.into(), a));
        assert_ne!(original, key(a, Version::V4.into(), a));
        assert_ne!(original, key(a, Version::V3.into(), b));
    }

    #[test]
    fn only_reachable_declarations_change_the_lookup() {
        // Same block boundaries and name grammar as Ukehi. Includes a self-call,
        // a name prefix collision and the generated helpers on payload enums.
        let defs = "noncomputable section\n\n\
                    inductive m_a.T_T where\n  | v_X\n\
                    def m_a.tag_T : MakotoPkg.m_a.T_T → Int\n  | .v_X => 0\n\
                    def m_a.field_T_0_0 : MakotoPkg.m_a.T_T → Int\n  | .v_X => 4\n\n\
                    def m_a.sf_f := MakotoPkg.m_a.field_T_0_0 MakotoPkg.m_a.T_T.v_X\n\n\
                    def m_a.sf_ff := 7\n\n\
                    def m_a.sf_g := MakotoPkg.m_a.sf_g + MakotoPkg.m_a.sf_f\n\n\
                    end\nend MakotoPkg\n";
        let lookup = |defs: &str, statement: &str| {
            dependencies(statement, &index(defs).unwrap(), &BTreeSet::new())
        };
        for statement in [
            "MakotoPkg.m_a.sf_g = 0",
            "(MakotoPkg.m_a.T_T.v_X = x)",
            "MakotoPkg.m_a.tag_T x = 0",
            "∀ x : List MakotoPkg.m_a.T_T, True",
        ] {
            let original = lookup(defs, statement);
            assert!(original.is_some());
            assert_eq!(original, lookup(&defs.replace(":= 7", ":= 8"), statement));
            assert_ne!(original, lookup(&defs.replace("=> 4", "=> 5"), statement));
        }
        assert_eq!(lookup(defs, "MakotoPkg.m_a.sf_missing"), None);
        assert!(index(&defs.replace("m_a.sf_f\n", "m_a.sf_missing\n")).is_none());
    }
}
