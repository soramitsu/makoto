#!/bin/sh
# Lean's SAT process adapter. A candidate is only returned for the exact
# regenerated problem. Lean and the independent RUP reader check the proof.
set -eu
if [ "$#" -lt 2 ]; then echo 'expected DIMACS and LRAT paths' >&2; exit 1; fi
# A refutation can take hundreds of megabytes. Share its blocks with the
# original where the filesystem supports cloning. Unlike a hard link, a
# later write to either file leaves the other one unchanged.
copy() {
    if [ "$(uname -s)" = Darwin ]; then
        /bin/cp -c "$1" "$2"
    else
        cp --reflink=auto "$1" "$2" 2>/dev/null || cp "$1" "$2"
    fi
}
cnf=$1
proof=$2
packed=
old=${MAKOTO_CORE_REPLAY_DIR:-}
if [ -z "$old" ] && [ -n "${MAKOTO_CORE_WITNESS_INDEX:-}" ]; then
    if command -v sha256sum >/dev/null 2>&1; then
        digest=$(sha256sum < "$cnf")
    else
        digest=$(shasum -a 256 < "$cnf")
    fi
    candidate=$MAKOTO_CORE_WITNESS_INDEX/${digest%% *}
    if [ -f "$candidate/problem.cnf" ] &&
        { [ -f "$candidate/refutation.lrat" ] || [ -f "$candidate/refutation.lrat.gz" ]; }; then
        old=$candidate
    fi
fi
if [ -n "$old" ]; then
    if ! cmp -s "$cnf" "$old/problem.cnf"; then
        echo 'regenerated DIMACS does not match retained evidence' >&2
        exit 1
    fi
    # Older archives hold the raw proof. Newer ones may hold it compressed.
    if [ ! -f "$old/refutation.lrat" ] && [ -f "$old/refutation.lrat.gz" ]; then
        packed=$old/refutation.lrat.gz
        sh "$(dirname "$0")/proof_store.sh" unpack "$packed" "$proof" || exit 1
    else
        copy "$old/refutation.lrat" "$proof"
    fi
else
    # Forward all arguments and both output streams. A solver failure
    # or a satisfiable input must never populate the evidence directory.
    status=0
    "${MAKOTO_CORE_CADICAL:?missing CaDiCaL executable}" "$@" || status=$?
    if [ "$status" != 20 ]; then exit "$status"; fi
fi
dest=${MAKOTO_CORE_LRAT_DIR:?missing evidence output directory}
copy "$cnf" "$dest/problem.cnf"
copy "$proof" "$dest/refutation.lrat"
# Let the next archive share this compressed copy instead of making its own.
if [ -n "$packed" ]; then copy "$packed" "$dest/refutation.lrat.gz"; fi
if [ -n "$old" ]; then printf 's UNSATISFIABLE\n'; fi
exit 20
