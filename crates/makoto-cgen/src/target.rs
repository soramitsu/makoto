//! Scheduling preferences, separate from platform ABI and runtime support.
use crate::{sha256, Mode};
use makoto_core::{FnId, Program};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Target {
    Portable,
    Arm64,
    Metal,
}

impl Target {
    pub fn from_recipe(host: Option<crate::Target>) -> Self {
        use crate::Target::*;
        match host {
            Some(Arm64AppleMacos | Arm64LinuxMusl | Arm64Windows) => Self::Arm64,
            _ => Self::Portable,
        }
    }

    /// Optional helpers for the word-state, word-block ABI. A byte-only
    /// compressor cannot establish the encoding or ordering of the words.
    /// Identification uses the complete normalized graph, never a source name.
    pub(crate) fn sha256_kernel(self, program: &Program, mode: Mode) -> Option<String> {
        if mode != Mode::Release
            || self == Self::Portable
            || crate::profile::uses_02(program)
            || !program
                .fns
                .iter()
                .enumerate()
                .any(|(index, _)| sha256::recognize_words(program, FnId(index as u32)))
        {
            return None;
        }
        let (template, width) = match self {
            Self::Portable => return None,
            // Two vector halves and four schedule vectors per in-flight chain.
            // Leave eight of the 32 vector registers for constants and temporaries.
            Self::Arm64 => (include_str!("sha256/arm64.h"), group_width(32, 8, 6)),
            // Bound unrolled loads to a small live window. Count in scalar words:
            // state, feed-forward and scratch occupy 24, each vector adds four.
            // 32 is a scheduling budget, not the physical GPU register count.
            Self::Metal => (include_str!("sha256/rounds.metal"), group_width(32, 24, 4)),
        };
        Some(template.replace("@WIDTH@", &width.to_string()))
    }
}

// Power-of-two groups let the backend fold the circular subscripts.
// Pick the largest group that fits, with a scalar fallback.
fn group_width(budget: usize, fixed: usize, per_item: usize) -> usize {
    let capacity = budget.saturating_sub(fixed) / per_item;
    1 << capacity.max(1).ilog2()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::emission_tests::program;

    #[test]
    fn schedules_are_bounded_and_follow_the_recipe() {
        assert_eq!(
            Target::from_recipe(Some(crate::Target::Arm64AppleMacos)),
            Target::Arm64
        );
        assert_eq!(Target::from_recipe(None), Target::Portable);
        assert_eq!(group_width(32, 8, 6), 4);
        assert_eq!(group_width(32, 24, 4), 2);
        assert_eq!(group_width(32, 20, 4), 2);
        assert_eq!(group_width(16, 20, 4), 1);
    }

    #[test]
    fn helpers_require_a_recognized_release_compression_graph() {
        let source = concat!(
            include_str!("../../kamotsu/tests/fixtures/sha256_block.mkt"),
            "\n",
            include_str!("../../kamotsu/tests/fixtures/sha256_word_pair.mkt"),
            "\nfn main() {}"
        );
        let good = program(&source.replace("compress", "renamed"));
        let changed = program(&source.replace("0x428a2f98", "0x428a2f99"));
        // The byte compressor is still valid under both of these mutations.
        let wrong_endian = program(&source.replace("(word >> 24)", "(word >> 23)"));
        let mixed = format!("{source}\nfn service(x: u128) -> u128 {{ x }}");
        let services = makoto_front::check_linked_package_as(
            makoto_front::LanguageProfile::V0_2,
            &[("src/main.mkt", mixed.as_bytes())],
            &makoto_front::Options {
                package: "mixed".into(),
                granted: None,
            },
            &[],
        )
        .unwrap()
        .program;
        assert!(Target::Portable
            .sha256_kernel(&good, Mode::Release)
            .is_none());
        for (target, schedule, instruction) in [
            (Target::Arm64, "MK_SHA256_LANES = 4", "vsha256hq_u32"),
            (
                Target::Metal,
                "constexpr uint width = 2",
                "mk_sha_round_vectors",
            ),
        ] {
            let code = target.sha256_kernel(&good, Mode::Release).unwrap();
            assert!(code.contains(schedule) && code.contains(instruction));
            assert!(!code.contains("@WIDTH@"));
            assert!(target.sha256_kernel(&good, Mode::Checked).is_none());
            for other in [&changed, &wrong_endian, &services] {
                assert!(target.sha256_kernel(other, Mode::Release).is_none());
            }
        }
    }
}
