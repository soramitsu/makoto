#!/usr/bin/env bash
# Run the hosts that call batch_paths.sh with a stand-in for each program.
# Then let one call after another end with status 0 and no answer. None of
# these runs may succeed. No archive, solver, Lean or build is needed.
set -euo pipefail
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(cd "$(dirname "$0")/.." && pwd)
dir=$(mktemp -d)
# Only a run that reaches its end may report success.
finished=
trap 'status=$?; rm -rf "$dir"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
trap 'echo "stopped by a signal" >&2; exit 143' HUP INT TERM
# shellcheck source=silent.sh
. "$here/batch_paths/silent.sh"

host=$dir/repo/formal/native/reconciliation
mkdir -p "$host/timed_closure" "$host/adaptive_release" "$host/payment_links"
for name in adaptive_rows adaptive_verify payment_verify reservation_host release_host count_sources; do
    cp "$here/$name.sh" "$host/"
done
echo '{}' >"$host/adaptive_release/pins.json"
echo '{}' >"$host/payment_links/study.json"
# The stand-in for every program and for every host that has its own test.
cat >"$dir/program" <<'S'
#!/bin/sh
case ${1:-} in
    study-tools) echo "$TOOLS"; exit ;;
    study-gate|faster) echo "$FASTER"; exit ;;
    caller-addresses) echo '1 2'; exit ;;
esac
while [ "$#" -gt 1 ]; do
    if [ "$1" = --output ]; then
        mkdir "$2"
        echo '{}' >"$2/adaptive-induction.json"
        echo '{}' >"$2/linked.json"
    fi
    shift
done
echo answer
S
chmod +x "$dir/program"
for name in ADAPTIVE_RELEASE PAYMENT_LINKS PYTHON CLOSURE_CHECKS BATCH_RELEASE MACHO_IMAGE TIMED_CLOSURE BATCH_ADAPTER; do
    quiet "$name" "$dir/program"
    export "$name=$dir/quiet/$name"
done
for name in batch_paths adaptive_caller adaptive_replay delta_verify linked_verify timed_closure/replay; do
    quiet "${name##*/}" "$dir/program"
    cp "$dir/quiet/${name##*/}" "$host/$name.sh"
done
export KAMOTSU=false FASTER=true TOOLS=true

data=$dir/data
mkdir -p "$data/tools" "$data/lean" "$data/machine/core-rows"
for name in adaptive valid-first payment-first residual leading; do
    mkdir -p "$data/machine/$name/package/target/release"
    echo artifact >"$data/machine/$name/package/target/release/niue_fee_reconciliation"
done
for name in faster-slices faster-chain first/slices first/chain slices chain; do
    mkdir -p "$data/$name"
    for file in main.rs selfcheck.rs oracles.rs timing.rs kernel.c kernel.o measure; do echo "$file" >"$data/$name/$file"; done
done
echo tool >"$data/tools/kamotsu"
echo tool >"$data/tools/makotoc"
echo body >"$data/body"

both='sh bash'
rows() { silent "$both" "$1" "$host/adaptive_rows.sh" "$data/machine" "${@:2}"; }
rows . --accepted residual
rows . --row payment-first
rows 'append|batch_paths .* 3$' --rows residual
rows . --sample residual --body "$data/body" --layout "$data/body"
rows batch_paths --certify payment-first --replay "$data/machine" --mutations
study=(--machine "$data/machine" --study "$data" --candidate "$data" --tools "$data/tools" --lean-bin "$data/lean")
# The two builds and the two loops take the same steps. One call of each
# request, and one for each other place that makes it, covers every line.
silent "$both" ' 1$' "$host/adaptive_verify.sh" "${study[@]}" --delta-archive "$data" --mutations --replay-lrat --require-faster
TOOLS=residual
silent "$both" '( 1|code 5|caller-file 5|-OB [23]|release 2|study-pins 2)$' "$host/payment_verify.sh" "${study[@]}" --delta-archive "$data" --previous "$data" \
    --repeat-archive "$data" --require-faster
# Another variant compares two more images and links its proof.
silent "$both" '(index 1|code 3|-OB [234]|linked_verify .* 1)$' "$host/payment_verify.sh" "${study[@]}" \
    --delta-archive "$data" --previous "$data" --leading "$data" --direct "$dir/published"
# A report that is not faster is still printed, with status 2.
FASTER=false
calls bash '' "$host/payment_verify.sh" "${study[@]}" --delta-archive "$data" --previous "$data" --require-faster
[[ $code == 2 && $(cat "$dir/out") == answer ]]
TOOLS=true
calls bash '' "$host/adaptive_verify.sh" "${study[@]}" --require-faster
[[ $code == 2 && $(cat "$dir/out") == answer ]]
echo "callers passed ($(silenced) silent calls)"
finished=yes
