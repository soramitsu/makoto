#!/bin/sh
# Compile the observer once. The driver and observer share only the files
# in the scratch package. No reference timing or installed Lean is needed.
set -eu
[ "$#" -ge 2 ] || { echo 'usage: check.sh SEED KAMOTSU [CASE ...]' >&2; exit 2; }
absolute() { case "$1" in /*) printf '%s\n' "$1" ;; *) printf '%s\n' "$PWD/$1" ;; esac; }
seed=$(absolute "$1")
driver=$(absolute "$2")
shift 2
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/learn-state.XXXXXXXX")
tmp=$(CDPATH='' cd "$tmp" && pwd -P)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
export LC_ALL=C OPTIMIZE=${OPTIMIZE:--O0}
sh "$here/build.sh" "$seed" "$tmp/check"
"$tmp/check" admission
echo 'Synthesis admission and final reproof checks passed'
[ "$#" -gt 0 ] || set -- latency joint focused selectors synthesis
for name do
    case "$name" in latency|joint|focused|selectors|synthesis) ;; *) echo "unknown case $name" >&2; exit 2 ;; esac
    dest=$tmp/$name
    sh "$here/publish.sh" "$driver" "$dest" "$name" || {
        for f in "$dest"/*.log "$dest"/*.events; do
            if [ -f "$f" ]; then tail -2 "$f" | cut -c1-250 >&2; fi
        done
        exit 1
    }
    cd "$dest"
    case "$name" in
        latency)
            for variant in timed tied; do
                "$tmp/check" "$variant" "$variant/learn.json" "$variant.json"
                # Replaying a valid proof must not conceal a forged
                # winner, percentile or pooled ratio.
                for field in selected_attempt p05_ns pooled_speedup; do
                    sed "s/\"$field\": [0-9][0-9.e+-]*/\"$field\": 99/" "$variant.json" >changed
                    if cmp -s changed "$variant.json"; then exit 1; fi
                    code=0
                    "$tmp/check" "$variant" "$variant/learn.json" changed 2>rejected || code=$?
                    [ "$code" = 1 ] || exit 1
                done
            done ;;
        joint) "$tmp/check" joint chosen/learn.json chosen.json chosen/src/step.mkt rejected.events ;;
        focused|selectors) "$tmp/check" "$name" chosen/learn.json chosen.json ;;
        synthesis) "$tmp/check" synthesis chosen/learn.json chosen.json chosen/src/step.mkt original ;;
    esac
    echo "$name passed"
done
