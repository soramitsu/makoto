//! Native and portable CRC-16 kernels against the independent bit recurrence.
#[path = "behavior/native.rs"]
mod native;

#[test]
fn ccitt_matches_reference_at_all_alignments() {
    for selection in ["", "#define MK_CCITT_TEST_PORTABLE 1"] {
        let source = format!(
            "#include <stddef.h>\n#include <stdint.h>\n#include <stdlib.h>\n{selection}\n{}\n{}",
            include_str!("../src/crc16.c"),
            include_str!("differential/crc16_kernel.c")
        );
        for sanitize in [false, true] {
            let result = native::compile_and_run(&source, sanitize);
            assert!(
                result.status.success(),
                "selection {selection:?}, sanitized {sanitize}: {result:?}"
            );
        }
    }
}
