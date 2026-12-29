#!/usr/bin/env bash
# Exercise the actual validator, scheduler and interpreter on the
# checked frame controls, including limits and a rejected program.
set -euo pipefail
[[ $# == 4 ]] || { echo "usage: $0 SOURCE RUST_HARNESS LEAN_TREE NEW_WORK" >&2; exit 2; }
root=$1 work=$4
mkdir -- "$work"
if [[ -n ${FRAME_EVENT_DEPS:-} ]]; then
    deps=$(cd "$FRAME_EVENT_DEPS" && pwd -P)
    echo 'Trusting the supplied Rust libraries for the frame controls.'
else
    # Give this build its own target. The control program needs only
    # the public interpreter, validator and Core crates.
    (cd "$root" && CARGO_PROFILE_DEV_DEBUG=0 CARGO_INCREMENTAL=0 cargo build \
        --offline --locked -p makoto-interp --target-dir "$work/target")
    deps=$work/target/debug/deps
fi
shopt -s nullglob
libs=()
for name in makoto_core makoto_validate makoto_interp; do
    candidates=("$deps"/lib"$name"-*.rlib)
    [[ ${#candidates[@]} == 1 ]] || { echo "expected one $name library in $deps" >&2; exit 1; }
    libs+=(--extern "$name=${candidates[0]}")
done
rustc --edition 2024 -D warnings --crate-name frame_events -L "dependency=$deps" \
    "${libs[@]}" "$2" -o "$work/runner"
"$work/runner" > "$work/observed"
LEAN_PATH="$3" lean -j1 --stdin > "$work/expected" <<'LEAN'
import FrameEventControls
#eval NativeProof.Frames.Storage.Memory.Events.Trials.rows.forM fun row => IO.println row
LEAN
[[ $(wc -l < "$work/expected") == 8 ]]
cmp "$work/expected" "$work/observed"
echo 'Matched eight interpreter returns, tick counts and mutable referents. Checked 12 resource limits and four refusals.'
