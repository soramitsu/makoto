#!/bin/sh
# Run inside the private tree prepared by Makoto. Cargo also needs to
# discover the targets of the other members in the frozen workspace.
set -eu
for member in crates/*; do
    if [ ! -d "$member/src" ]; then cp -R "$1/$member/src" "$member/src"; fi
done
export RUSTUP_TOOLCHAIN=1.94.1 CARGO_INCREMENTAL=0 CARGO_PROFILE_TEST_DEBUG=0
export CARGO_TARGET_DIR="$PWD"/target MAKOTO_TASK_TRANSCRIPT="$PWD"/observed MAKOTO_TASK_PROGRAM="$PWD"/tasks.json
cargo test --locked --offline --quiet --jobs 2 -p makoto-interp --lib -- \
    --exact sched::cooperative_probe::cooperative_observations >test.log 2>&1 ||
    { tail -c 2500 test.log >&2; exit 1; }
grep -q '1 passed; 0 failed' test.log
echo 'Rust observer passed'
