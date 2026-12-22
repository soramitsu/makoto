//! Advice for open goals, computed only after a proof attempt. It cannot
//! select a profile, change the lock or turn a refusal into an acceptance.
use super::{classroom, Reporter};
use crate::native_proof::{PROFILE_4, PROFILE_5};
use crate::package::Package;
use crate::prove::{open_diagnostic, Outcome};
use makoto_base::Diagnostic;
use std::collections::BTreeSet;
use ukehi::{Class, Obligation, OpenReason};

#[derive(Default)]
pub(crate) struct GoalHints {
    classroom: bool,
    explained: BTreeSet<Class>,
    suggest_closed: bool,
    eligible: Option<BTreeSet<String>>,
}

impl Reporter {
    pub(crate) fn goal_hints(&self, profile: &str) -> GoalHints {
        GoalHints {
            classroom: self.classroom,
            suggest_closed: profile == PROFILE_4,
            ..Default::default()
        }
    }
}

impl GoalHints {
    pub(crate) fn diagnostic(
        &mut self,
        pkg: &Package,
        o: &Obligation,
        outcome: Option<&Outcome>,
    ) -> Diagnostic {
        let mut d = open_diagnostic(pkg, o, outcome);
        if !matches!(
            outcome,
            Some(Outcome::Open {
                reason: OpenReason::NoEvidence,
                ..
            })
        ) {
            return d;
        }
        if self.classroom && self.explained.insert(o.class) {
            d = classroom::explain(d, classroom::proof(o.class));
        }
        // Match the exact assertion site with the same eligibility scan that
        // generates profile 5 goals. Helpers in a test's call tree do not qualify.
        if self.suggest_closed && o.class == Class::Assert {
            let sites = self.eligible.get_or_insert_with(|| {
                ukehi::closed_test_sites(pkg.program())
                    .into_keys()
                    .collect()
            });
            if sites.contains(&o.id) {
                // A package may have many such assertions. Give the advice once.
                self.suggest_closed = false;
                // The command may have written a new lock since loading the source
                // snapshot, so give advice that works in either case.
                let advice = if pkg.manifest.proof_profile.as_deref() == Some(PROFILE_5) {
                    "Kamotsu.toml requests the new profile, but Kamotsu.lock still selects the older profile. Try a full proof in an unlocked copy."
                } else {
                    "To opt in, set proof_profile = \"makoto-linear/5\" under [toolchain] in Kamotsu.toml and run kamotsu test. If Kamotsu.lock pins the older profile, try an unlocked copy."
                };
                d = d.with_note(format!(
                    "This assertion is in a closed test. {PROFILE_4} reasons from function contracts.\n     \
                     {PROFILE_5} can also check the exact result by replaying this test with the trusted interpreter.\n     {advice}"
                ));
            }
        }
        d
    }
}
