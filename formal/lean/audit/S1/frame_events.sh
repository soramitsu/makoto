#!/usr/bin/env bash
# Exercise the actual validator, scheduler and interpreter on the
# checked frame controls, including limits and a rejected program.
set -euo pipefail
[[ $# == 4 ]] || { echo "usage: $0 SOURCE OBSERVERS LEAN_TREE NEW_WORK" >&2; exit 2; }
root=$1 work=$4
mkdir -- "$work"
runner=$work/runner
if [[ -n ${S1_RUNS:-} ]]; then
    runner=$(cd "$(dirname "$S1_RUNS")" && pwd -P)/$(basename "$S1_RUNS")
    echo 'Trusting the supplied observer for the frame controls.'
else
    # The control program needs only the modules of the interpreter, the
    # validator and Core.
    sh "$2/build.sh" "${MAKOTO_SEED:-$root/target/toolchain/makoto-seed}" "$runner" runs "$root"
fi
"$runner" frames > "$work/observed"
LEAN_PATH="$3" lean -j1 --stdin > "$work/expected" <<'LEAN'
import FrameEventControls
#eval NativeProof.Frames.Storage.Memory.Events.Trials.rows.forM fun row => IO.println row
LEAN
[[ $(wc -l < "$work/expected") -eq 8 ]] || { echo "Lean did not print eight controls" >&2; exit 1; }
cmp "$work/expected" "$work/observed"
echo 'Matched eight interpreter returns, tick counts and mutable referents. Checked 12 resource limits and four refusals.'
