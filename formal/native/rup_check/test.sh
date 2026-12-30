#!/bin/sh
# Check the same documents with the independent streaming implementation.
# A nonzero status from the compiler or an abnormal exit is not a refusal.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    bin="$work/target/debug/rup_check"
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
c++ -std=c++17 -O3 -Wall -Wextra -Werror "$here/../rup.cpp" -o "$work/streaming"
cd "$work"
count=0
compare() {
    count=$((count+1))
    printf '%b' "$2" > problem.cnf
    printf '%b' "$3" > proof.lrat
    for checker in "$bin" ./streaming; do
        status=0
        "$checker" problem.cnf proof.lrat >out 2>err || status=$?
        if [ "$status" != "$1" ] || [ -s out ]; then
            echo "RUP checker disagreement for case $count ($checker)" >&2
            cat err >&2
            exit 1
        fi
    done
}
simple='p cnf 1 2\n1 0\n-1 0\n'
via='p cnf 2 3\n1 2 0\n-1 0\n-2 0\n'
compare 0 "$via" '4 2 0 2 1 0\n4 d 2 0\n5 0 3 4 0\n'
compare 1 "$via" '4 2 0 2 1 0\n4 d 4 0\n5 0 3 4 0\n'
compare 1 'p cnf 2 1\n1 2 0\n' '2 0 1 0\n'
compare 1 "$simple" '3 0 1 -2 0\n'
compare 0 'p cnf 1 2\n1 1 0\n-1 0\n' '3 0 1 2 0\n'
compare 1 "$simple" '2 0 1 2 0\n'
compare 1 'p cnf 1 1\n1 0\n' '2 1 -1 0 0\n'
compare 0 'p cnf 2 1\n0\n' ''
compare 1 'p cnf 1 1\n2 0\n' '2 0 1 0\n'
compare 1 'p cnf 1 2\n1 0\n' ''
compare 1 "$simple" '3 0 0\n'
compare 0 'c test\r\np cnf 3 2\r\n3 0\r\n-3 0' '999999999999 0 1 2 0'
compare 0 "$simple" '7 -1 1 0 0\n9 d 7 0\n12 0 1 2 0\n'
compare 0 "$via" '7 2 0 2 1 0\n8 0 7 3 0\n'
compare 1 "$via" '7 2 0 2 1 0\n7 d 7 0\n8 0 7 3 0\n'
compare 1 "$via" '7 2 0 2 1 0\n8 0 7 7 3 0\n'
compare 1 "$simple" '3 0 1 2 9 0\n'
compare 1 "$simple" '3 0 1 2 0\n4 0 1 0\n'
compare 1 "$simple" '3 d 0 0\n4 0 1 2 0\n'
compare 1 "$simple" '3 d -1 0\n4 0 1 2 0\n'
compare 1 "$simple" '3 0 1 2\n'
compare 1 "$simple" '3 0 1 2 0 0\n'
compare 1 "$simple" '3 0 3 0\n'
compare 1 "$simple" '3 -9223372036854775808 0 1 2 0\n'
compare 1 "$simple" '9223372036854775808 0 1 2 0\n'
compare 1 'p cnf 0 0\n' ''
compare 1 'p cnf 1 2\n1 0 0\n-1 0\n' '3 0 1 2 0\n'
compare 1 'p cnf 1 2\n1 0\n-1 0\n0\n' '4 0 1 2 0\n'
compare 1 '' ''
echo "Both checkers passed $count acceptance and rejection cases."

# Exercise archive selection without a SAT search or a Lean installation.
adapter="$here/../core_lrat.sh"
export MAKOTO_CORE_LRAT_DIR="$work/returned bytes"
mkdir "$MAKOTO_CORE_LRAT_DIR" index
printf '%b' "$simple" > formula
if command -v sha256sum >/dev/null 2>&1; then
    digest=$(sha256sum < formula)
else
    digest=$(shasum -a 256 < formula)
fi
old="$work/index/${digest%% *}"
mkdir "$old"
cp formula "$old/problem.cnf"
printf '3 0 1 2 0\n' > "$old/refutation.lrat"
expect_status() {
    status=0
    "$adapter" formula result >out 2>err || status=$?
    if [ "$status" != "$1" ]; then cat err >&2; exit 1; fi
}
unset MAKOTO_CORE_REPLAY_DIR MAKOTO_CORE_CADICAL
export MAKOTO_CORE_WITNESS_INDEX="$work/index"
expect_status 20
grep -Fxq 's UNSATISFIABLE' out
cmp result "$old/refutation.lrat"
cmp formula "$MAKOTO_CORE_LRAT_DIR/problem.cnf"
cmp result "$MAKOTO_CORE_LRAT_DIR/refutation.lrat"
"$bin" formula result
# Returned files may share blocks with the archive. Changing them must not
# change the archive, and the next replay must replace the changed bytes.
cp "$old/refutation.lrat" expected
printf 'changed\n' >> result
printf 'changed\n' > "$MAKOTO_CORE_LRAT_DIR/refutation.lrat"
cmp expected "$old/refutation.lrat"
expect_status 20
cmp expected result
cmp expected "$MAKOTO_CORE_LRAT_DIR/refutation.lrat"
export MAKOTO_CORE_REPLAY_DIR="$old"
unset MAKOTO_CORE_WITNESS_INDEX
expect_status 20
printf 'c different bytes\n' >> formula
expect_status 1
grep -Fq 'regenerated DIMACS does not match retained evidence' err
cmp "$old/problem.cnf" "$MAKOTO_CORE_LRAT_DIR/problem.cnf"
echo 'Checked indexed and explicit evidence, independent copies and a changed DIMACS input.'
