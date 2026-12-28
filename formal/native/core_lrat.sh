#!/bin/sh
# Lean's SAT process adapter. A candidate is only returned for the exact
# regenerated problem. Lean and the independent RUP reader check the proof.
set -eu
if [ "$#" -lt 2 ]; then echo 'expected DIMACS and LRAT paths' >&2; exit 1; fi
cnf=$1
proof=$2
old=${MAKOTO_CORE_REPLAY_DIR:-}
if [ -z "$old" ] && [ -n "${MAKOTO_CORE_WITNESS_INDEX:-}" ]; then
    if command -v sha256sum >/dev/null 2>&1; then
        digest=$(sha256sum < "$cnf")
    else
        digest=$(shasum -a 256 < "$cnf")
    fi
    candidate=$MAKOTO_CORE_WITNESS_INDEX/${digest%% *}
    if [ -f "$candidate/problem.cnf" ] && [ -f "$candidate/refutation.lrat" ]; then
        old=$candidate
    fi
fi
if [ -n "$old" ]; then
    if ! cmp -s "$cnf" "$old/problem.cnf"; then
        echo 'regenerated DIMACS does not match retained evidence' >&2
        exit 1
    fi
    cp "$old/refutation.lrat" "$proof"
else
    # Forward all arguments and both output streams. A solver failure
    # or a satisfiable input must never populate the evidence directory.
    status=0
    "${MAKOTO_CORE_CADICAL:?missing CaDiCaL executable}" "$@" || status=$?
    if [ "$status" != 20 ]; then exit "$status"; fi
fi
dest=${MAKOTO_CORE_LRAT_DIR:?missing evidence output directory}
cp "$cnf" "$dest/problem.cnf"
cp "$proof" "$dest/refutation.lrat"
if [ -n "$old" ]; then printf 's UNSATISFIABLE\n'; fi
exit 20
