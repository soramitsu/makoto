//! The opt-in native closed-test goal. The modular statement is still generated
//! in full by the ordinary rules, independently of the choice of evidence.

use makoto_base::{to_canonical, Digest};
use makoto_core::{closed_test_assertions, FnId, Program};
use serde_json::json;
use std::collections::BTreeMap;

/// Rule version for the native closed-test statement of `makoto-linear/5`.
pub const CLOSED_TEST_RULE_VERSION: u32 = 3;

/// Index the direct assertion obligations of eligible tests in a validated
/// program. No site in a declaration, helper proof or callee inherits the
/// eligibility of its caller. All sites retain their original obligation IDs.
pub fn closed_test_sites(p: &Program) -> BTreeMap<String, (FnId, u32)> {
    let mut sites = BTreeMap::new();
    for (index, f) in p.fns.iter().enumerate().filter(|(_, f)| f.test) {
        let test = FnId(index as u32);
        if let Some(assertions) = closed_test_assertions(p, test) {
            for site in assertions {
                sites.insert(format!("{}#s{site}.assert.1", f.name), (test, site));
            }
        }
    }
    sites
}

/// The canonical native statement for an ID in [`closed_test_sites`].
///
/// The first disjunct is the complete modular proposition. The second means
/// that the test identified by `id` in the program with Core digest `core`
/// reduces from its empty entry to a normal unit return, with the specified
/// assertion true at every visit. This includes zero visits when the complete
/// reduction never enters that branch. Neither disjunct discharges any other
/// obligation. Both the source identity and the original statement are bound
/// regardless of the selected proof.
pub fn closed_test_statement(core: &str, id: &str, original: &str) -> String {
    let statement = json!({
        "profile": "makoto-linear/5",
        "or": [
            {"modular": original},
            {"all_assert_visits": {"core": core, "obligation": id}},
        ],
    });
    to_canonical(&statement).expect("a closed test statement is canonical JSON")
}

/// A1 §9 digest of a [`closed_test_statement`] under its own rule version.
pub fn closed_test_digest(prelude: &Digest, definitions: &Digest, statement: &str) -> Digest {
    crate::emit::digest_statement(CLOSED_TEST_RULE_VERSION, prelude, definitions, statement)
}
