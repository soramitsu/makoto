#!/bin/sh
# A real ledger is refused by the compiler before lref_admission::measurable
# can run. Keep the direct guard checks in state_admission.mkt as well.
set -eu
[ "$#" = 1 ] || { echo 'usage: assumption-check.sh KAMOTSU' >&2; exit 2; }
case $1 in /*) driver=$1 ;; *) driver=$PWD/$1 ;; esac
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/learn-assumption.XXXXXXXX")
tmp=$(CDPATH='' cd "$tmp" && pwd -P)
trap 'rm -r "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cd "$tmp"
mkdir home cache empty scratch source source/src
export LC_ALL=C HOME="$tmp/home" XDG_CACHE_HOME="$tmp/cache" TMPDIR="$tmp/scratch"
export ELAN_HOME="$tmp/no-elan" KAMOTSU_EVIDENCE_CACHE=off

# Use the focused schedule fixture and the uncalled helper of the
# soundness suite. Neither public function depends on the helper.
awk '
    /^; / { take = ($0 == "; focused_search_requires_each_family_and_replays_the_winner"); next }
    take && /^run / { exit }
    take && /^put / {
        if (file != "") close(file)
        file = $2
        if (file !~ /^source\/(Kamotsu\.toml|inputs\.json|src\/step(\.spec)?\.mkt)$/) exit 1
        next
    }
    take && /^\|/ { print substr($0,2) > file }
    take && /^>/ { printf "%s",substr($0,2) > file }
' "$here/../../refine_command/recorded/packages.txt"
helper=$here/../../../package-tests/fixtures/soundness/assume_in_uncalled_helper/src/main.mkt
sed -n '/^fn helper()/,/^}/p' "$helper" >>source/src/step.mkt
for file in Kamotsu.toml inputs.json src/step.mkt src/step.spec.mkt; do [ -s "source/$file" ]; done
cp -R source original
cp -R source clean
sed '/^    assume false;$/d' source/src/step.mkt >clean/src/step.mkt

fail() {
    echo "assumption-check.sh failed during $name" >&2
    tail -n 5 "$name.events" "$name.err" >&2
    exit 1
}

# All stages come from the installed distribution. Leave Clang and Lean
# outside the search path, including on an unexpected admission.
request() {
    name=$1
    package=$2
    want=$3
    shift 3
    code=0
    PATH="$tmp/empty" "$driver" --package "$tmp/$package" --message-format json "$@" \
        >"$name.events" 2>"$name.err" </dev/null || code=$?
    [ "$code" = "$want" ] || fail
}
diagnostic() {
    grep -F "\"code\":\"$1\",\"kind\":\"diagnostic\"" "$name.events" |
        grep -F "\"message\":\"$2\"" | grep -Fq '"severity":"error"' || fail
}

request control clean 0 learn --compare --semantic --item step::exact --as step::preview \
    --prove-equivalent all --out "$tmp/accepted"
grep -Fq '"assumptions": 0' accepted/learn.json || fail
grep -Fq '"method": "core-state-semantic-v1"' accepted/learn.json || fail
grep -Fq '"status": "proved"' accepted/learn.json || fail

request audit source 1 audit
entry='assumption ledger: assume `step::helper#s0`: false'
diagnostic K0203 "$entry"
grep -F '"kind":"audit","ledger":[{"id":"step::helper#s0","kind":"assume","span":"src/step.mkt:' audit.events |
    grep -Fq '","statement":"false"}]' || fail
for action in synthesize superoptimize; do
    case $action in
        synthesize) set -- --schedule-families invert-exit ;;
        superoptimize) set -- --opaque-callees --search-budget 1 ;;
    esac
    request "$action" source 1 learn "--$action" --semantic --item step::exact --as step::preview \
        --prove-equivalent all --inputs "$tmp/source/inputs.json" --optimize latency --selection native \
        --out "$tmp/$action" "$@"
    diagnostic K0203 "$entry"
    diagnostic K0208 'compilation refused: the package contains unproven assumptions'
    [ "$(grep -c '"severity":"error"' "$name.events")" = 2 ] || fail
    if grep -Eq '"kind":"(synthesis|equivalence|latency|learn)"' "$name.events"; then fail; fi
    [ ! -e "$action" ] && [ ! -L "$action" ] || fail
    diff -r original source || fail
    echo "$action refused the audited assumption before measurement"
done
