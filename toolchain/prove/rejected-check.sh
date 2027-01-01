#!/bin/sh
# Check what the user is told when Lean rejects a generated module: which
# source item each message is about, and the place when there is only one.
#   rejected-check.sh [COMPILER]         (default target/toolchain/makoto-seed)
#   rejected-check.sh --built PROGRAM TESTS
# The tests also refuse a base that is not the one of the goals. Lean itself is
# not needed. The program is examples/ledger, whose spec function `sum` is
# recursive.
set -eu
root=$(CDPATH='' cd "$(dirname "$0")/../.." && pwd -P)
cd "$root"
tmp=$(mktemp -d "${TMPDIR:-/tmp}/prove-rejected.XXXXXXXX")
tmp=$(CDPATH='' cd "$tmp" && pwd -P)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { echo "prove/rejected-check.sh: $*" >&2; exit 1; }

if [ "${1:-}" = --built ]; then program=$2 tests=$3 compiler=
else
    compiler=${1:-target/toolchain/makoto-seed}
    program=$tmp/cases tests=$tmp/tests
    modules=
    add() { # DIRECTORY PREFIX NAME ...
        prefix=toolchain/$1/$2
        shift 2
        for name do modules="$modules $prefix$name"; done
    }
    add certify cert_ text value names toml codes schema semver report manifest number json digest
    add image '' core_ids image core_types
    add core '' wire declarations specs execution
    add obligations ob_ class term names world render state wd same host place call init exec profile items \
        ledger goals closed report contract spec linked defs
    add validate val_ print
    add base '' diag
    add sources src_ toml object
    add lean ln_ process measure toolchain verdict base evidence driver worker_test
    add recipe rc_ archive base target
    add prove pv_ lean open kernel base_test
    add nativeproof np_ map
    add commands cmd_ lessons report
    add interp int_ big heap types code eval body sched world state builtin exec run normal model cases \
        contract
    # The module names have no spaces.
    # shellcheck disable=SC2086
    sh toolchain/build-tool.sh "$compiler" toolchain/prove/rejected_cases.mkt "$program" --tests "$tests" \
        --host --std "binary64 byte_index byte_writer bytes decimal directory file_buffer file_snapshot float_shortest fs hex json json_object json_string json_text json_value little_endian path sha256 unicode utf8" -- $modules
fi
sh toolchain/lean/check.sh --worker-tests "$tests" "$compiler"
core=crates/makoto-core/tests/golden/ledger.core.json
for part in defs goals spans; do "$program" "$core" "$part" > "$tmp/$part"; done
# line FILE PREFIX
line() { awk -v prefix="$2" 'index($0, prefix) == 1 { print NR; exit }' "$1"; }
place() { sed -n "$1s/^[^ ]* //p" "$tmp/spans"; }
goal() { sed -n "$1s/ .*//p" "$tmp/spans"; }
is() { [ "$(sed -n "$1p" "$tmp/told")" = "$2" ] || { cat "$tmp/told" >&2; fail "line $1 is not: $2"; }; }
starts() { case $(sed -n "$1p" "$tmp/told") in "$2"*) ;; *) cat "$tmp/told" >&2; fail "line $1 does not start with: $2" ;; esac; }

# A recursive definition: its termination goals, once, and its place.
n=$(line "$tmp/defs" 'def m_ledger.sf_sum')
[ -n "$n" ] || fail "the definitions have no sum"
note="MakotoPkg/Defs.lean:$n:1: makoto_decreasing failed"
"$program" "$core" 'MakotoPkg.Defs rejected' "$note" "$note" > "$tmp/told"
case $(sed -n 1p "$tmp/told") in 'place -'|'') cat "$tmp/told" >&2; fail "the definition has no place" ;; esac
# The quotes belong to the message.
# shellcheck disable=SC2016
starts 2 'the definition of the recursive spec function `ledger::sum` was rejected at admission'
sed -n 2p "$tmp/told" | grep -qF "$(sed -n 's/^\(ledger::sum#[^ ]*termination[^ ]*\) .*/\1/p' "$tmp/spans" | head -1)" || fail "the termination goal is not named"
is 3 "$note"
is 4 "$note"
is 5 ''

# One goal gives its place. Two goals give none, and other notes stay last.
first="MakotoPkg/Goals.lean:$(line "$tmp/goals" 'def G1 :'):3: rejected"
count=$(wc -l < "$tmp/spans" | tr -d ' ')
last="MakotoPkg/Goals.lean:$(line "$tmp/goals" "def G$count :"):3: rejected"
[ "$(place 1)" != "$(place "$count")" ] || fail "the two goals share a place"
"$program" "$core" 'MakotoPkg.Goals rejected' "$first" > "$tmp/told"
is 1 "place $(place 1)"
sed -n 2p "$tmp/told" | grep -qF "\`$(goal 1)\`" || fail "the first goal is not named"
"$program" "$core" 'MakotoPkg.Goals rejected' "$first" "$last" 'unrelated location' > "$tmp/told"
is 1 'place -'
sed -n 2p "$tmp/told" | grep -qF "\`$(goal 1)\`" || fail "the first of two goals is not named"
sed -n 3p "$tmp/told" | grep -qF "\`$(goal "$count")\`" || fail "the last goal is not named"
is 4 "$first"
is 5 "$last"
is 6 'unrelated location'
# Another module is left as Lean reported it.
"$program" "$core" 'MakotoPkg.Other rejected' "$first" > "$tmp/told"
is 1 'place -'
is 2 "$first"
echo "prove/rejected-check.sh: passed"
