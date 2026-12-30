#!/bin/sh
# Run the current projection readers before publishing any Lean evidence.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
usage() {
    echo 'usage: regenerated_replay.sh --bundle DIR --lean-bin DIR --out NEW_DIR'
    echo '       --observations FILE [--jobs 1..20] [--trusted-objects DIR'
    echo '       [--memory-objects DIR] [--branch-objects DIR]]'
}
case ${1:-} in -h|--help) usage; exit 0 ;; esac
work=$(mktemp -d)
work=$(CDPATH='' cd -- "$work" && pwd -P)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
reader=${OPERAND_CHECKS:-}
if [ -z "$reader" ]; then
    cp -R "$here/operand_checks/src" "$here/operand_checks/Kamotsu.toml" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    reader=$work/target/debug/operand_checks
fi
if ! "$reader" replay-options "$@" >"$work/options"; then usage >&2; exit 2; fi
out=$(jq -er '.out' "$work/options")
if [ -e "$out" ] || [ -L "$out" ]; then echo 'choose a new output directory' >&2; exit 2; fi
lean=$(jq -er '."lean-bin"' "$work/options")
version=$("$lean/lean" --version)
case "$version" in 'Lean (version 4.30.0,'*) ;; *) echo 'requires Lean 4.30.0' >&2; exit 1 ;; esac
trusted=0
if jq -e 'has("trusted-objects")' "$work/options" >/dev/null; then
    echo 'Trusting 827 source-matched objects.'
    trusted=827
fi
"${PYTHON:-python3.12}" -OBS "$here/regenerated_projection.py" --observe-replay "$work"
"$reader" replay-write "$here" "$out" "$work/observations" "$work/sources" \
    "$work/reports" "$trusted" >"$work/result"
jq -r '"Checked \(.extension) extension modules and \(.conclusions) conclusions."' "$work/result"
