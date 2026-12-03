//! Check scalar and vector UTF-8 kernels at unaligned slice and allocation boundaries.
#[path = "behavior/native.rs"]
mod native;

#[test]
fn utf8_kernels_respect_exact_live_ranges() {
    for selection in ["", "#define MK_UTF8_TEST_PORTABLE 1\n"] {
        let source = format!(
            "#include <stdint.h>\n#include <stddef.h>\n#include <stdio.h>\n#include <stdlib.h>\n#include <string.h>\n{selection}{}\n{}",
            include_str!("../src/utf8.c"),
            include_str!("differential/utf8_kernel.c"),
        );
        for sanitize in [false, true] {
            let result = native::compile_and_run(&source, sanitize);
            assert!(
                result.status.success(),
                "{selection} (sanitizers {sanitize}): {}",
                String::from_utf8_lossy(&result.stderr)
            );
        }
    }
}
