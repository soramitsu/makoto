//! Compare generated native and portable CRC kernels with the bitwise wire recurrence.
#[path = "behavior/native.rs"]
mod native;

#[test]
fn crc64_kernels_match_the_wire_recurrence() {
    let headers =
        "#include <stddef.h>\n#include <stdint.h>\n#include <stdio.h>\n#include <stdlib.h>\n#include <string.h>\n";
    for (variant, selection) in [
        ("native", ""),
        ("portable", "#define MK_CRC64_TEST_PORTABLE 1\n"),
    ] {
        let source = format!(
            "{headers}{selection}{}\n{}\n{}",
            include_str!("../src/crc64.c"),
            include_str!("../src/copy_crc.c"),
            include_str!("differential/crc64_kernel.c")
        );
        for sanitize in [false, true] {
            let run = native::compile_and_run(&source, sanitize);
            assert!(
                run.status.success(),
                "{variant} (sanitizers {sanitize}): {}",
                String::from_utf8_lossy(&run.stderr)
            );
        }
    }
}
