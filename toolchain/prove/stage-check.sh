#!/bin/sh
# Check the proof stage as the package commands call it.
#   stage-check.sh [COMPILER [NAME ...]]      (default target/toolchain/makoto-seed)
#   stage-check.sh --built PROGRAM [NAME ...]
# The names are the programs of toolchain/nativeproof/evidence, by default
# the seven acceptance packages. For each the stage has to write the evidence
# that the reference archived for its release, byte for byte and in the order
# of the obligations. A second run finds all of it in the store of the first,
# and a third replays the written objects without a store or a search.
set -eu
root=$(CDPATH='' cd "$(dirname "$0")/../.." && pwd -P)
cd "$root"
tmp=$(mktemp -d "${TMPDIR:-/tmp}/prove-stage.XXXXXXXX")
tmp=$(CDPATH='' cd "$tmp" && pwd -P)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { echo "prove/stage-check.sh: $*" >&2; exit 1; }
if [ "${1:-}" = --built ]; then stage=$2; shift 2
else
    stage=$tmp/proof-stage
    compiler=${1:-target/toolchain/makoto-seed}
    [ "$#" -eq 0 ] || shift
    sh toolchain/prove/build.sh "$compiler" "$stage"
fi
[ "$#" -gt 0 ] || set -- codec divrem fill ledger mask search transfer
archive=$root/toolchain/nativeproof/evidence
cores=$root/crates/makoto-core/tests/golden
kernel=$root/formal/lean/audit/NativeProof/scalar_sources/fixture/core.json
# A store of its own, and no settings of the user.
export XDG_CACHE_HOME="$tmp/cache"
for name in $(env | sed -n 's/^\(KAMOTSU_[A-Z_]*\)=.*/\1/p'); do unset "$name"; done

# expect STATUS LOG ARGUMENT ...
expect() {
    wanted=$1 log=$2 got=0
    shift 2
    "$stage" "$@" > "$log" 2>&1 || got=$?
    [ "$got" -eq "$wanted" ] || { cat "$log" >&2; fail "status $got instead of $wanted: $*"; }
}
says() { grep -qF "$2" "$1" || { cat "$1" >&2; fail "$1 does not say: $2"; }; }
# The digest of the evidence of each obligation, or `-`.
digests() {
    { cat "$1/outcomes.json"; echo; } | sed 's/^\[//; s/},/}\
/g; s/null,/null\
/g' | sed -n 's/.*"evidence":"sha256:\([0-9a-f]*\)".*/\1/p; t
s/.*/-/p'
}
# The objects of a run, one on each line, in the order of the obligations.
objects() {
    digests "$1" | while read -r digest; do
        found=$(find "$1/evidence" -type f -name "*$digest*")
        [ -n "$found" ] || { echo "no object $digest"; continue; }
        cat "$found"
        echo
    done
}

one() {
    name=$1 core=$cores/$1.core.json
    head -n 1 "$archive/$name.txt" > "$tmp/$name.build"
    tail -n +2 "$archive/$name.txt" > "$tmp/$name.wanted"
    total=$(wc -l < "$tmp/$name.wanted" | tr -d ' ')
    set -- --rules=1 "--package=$name" "--output=$tmp/$name.found" "--store=$tmp/$name.store" --jobs=3
    expect 0 "$tmp/$name.log" "$@" "$kernel" "$tmp/$name.build" "$core"
    says "$tmp/$name.log" "$total of $total attempted obligations proved; 0 open"
    # Two goals with one statement share a witness, whoever finds it first.
    says "$tmp/$name.log" ", $total replays, "
    says "$tmp/$name.log" ', 0 rejected candidates'
    objects "$tmp/$name.found" > "$tmp/$name.objects"
    cmp "$tmp/$name.wanted" "$tmp/$name.objects" || fail "$name has other evidence than the reference"

    # The store has a witness for each goal, and each is replayed.
    set -- --rules=1 "--package=$name" "--output=$tmp/$name.again" "--store=$tmp/$name.store"
    expect 0 "$tmp/$name.log" "$@" "$kernel" "$tmp/$name.build" "$core"
    says "$tmp/$name.log" "0 searches, $total replays, $total cache hits, 0 rejected candidates"
    for part in goals.json outcomes.json report.json; do cmp "$tmp/$name.found/$part" "$tmp/$name.again/$part" || fail "$name: another $part from the store"; done
    diff -r "$tmp/$name.found/evidence" "$tmp/$name.again/evidence" || fail "$name: other evidence from the store"

    # The objects alone, as an independent verification has them.
    mkdir "$tmp/$name.given"
    at=0
    while read -r object; do printf '%s' "$object" > "$tmp/$name.given/$at"; at=$((at+1)); echo x; done < "$tmp/$name.wanted" > "$tmp/$name.given/list"
    set -- --rules=1 "--package=$name" "--output=$tmp/$name.replayed" "--replay=$tmp/$name.given"
    expect 0 "$tmp/$name.log" "$@" "$kernel" "$tmp/$name.build" "$core"
    cmp "$tmp/$name.found/outcomes.json" "$tmp/$name.replayed/outcomes.json" || fail "$name: another verdict of the replay"

    # An object without its first weight, one of another goal, and one
    # missing. A larger weight can still prove the goal.
    sed -n '1s/"weights":\[\[[0-9]*/"weights":[[0/p' "$tmp/$name.wanted" > "$tmp/$name.changed"
    printf '%s' "$(cat "$tmp/$name.changed")" > "$tmp/$name.given/0"
    [ -s "$tmp/$name.changed" ] && [ "$(cat "$tmp/$name.changed")" != "$(head -n 1 "$tmp/$name.wanted")" ] || fail "$name: nothing was changed"
    cp "$tmp/$name.given/1" "$tmp/$name.given/2"
    sed '4s/.*/-/' "$tmp/$name.given/list" > "$tmp/$name.list"
    mv "$tmp/$name.list" "$tmp/$name.given/list"
    set -- --rules=1 "--package=$name" "--output=$tmp/$name.refused" "--replay=$tmp/$name.given"
    # As for a release, the status says only that there is a verdict on each.
    expect 0 "$tmp/$name.log" "$@" "$kernel" "$tmp/$name.build" "$core"
    digests "$tmp/$name.refused" | awk '$0 == "-" { print NR }' > "$tmp/$name.open"
    printf '%s\n' 1 3 4 > "$tmp/$name.expected"
    cmp "$tmp/$name.expected" "$tmp/$name.open" || { cat "$tmp/$name.log" >&2; fail "$name: other goals are open than those with bad evidence"; }
    echo "prove/stage-check.sh: $name passed ($total obligations)"
}

running=
for name do one "$name" & running="$running $!"; done
bad=0
for process in $running; do wait "$process" || bad=1; done
[ "$bad" -eq 0 ] || exit 1

# What the stage does not take.
core=$cores/mask.core.json
head -n 1 "$archive/mask.txt" > "$tmp/build"
expect 3 "$tmp/log" --rules=1 "--output=$tmp/none" "$core" "$tmp/build" "$core"
says "$tmp/log" 'the arithmetic checker of this installation is not the audited one'
echo 'no digest' > "$tmp/bad"
expect 2 "$tmp/log" --rules=1 "--output=$tmp/none" "$kernel" "$tmp/bad" "$core"
says "$tmp/log" 'the build file holds no digest'
head -c 2000 "$core" > "$tmp/cut"
expect 1 "$tmp/log" --rules=1 "--output=$tmp/none" "$kernel" "$tmp/build" "$tmp/cut"
says "$tmp/log" 'the Core program is not valid'
mkdir "$tmp/taken"
expect 3 "$tmp/log" --rules=1 "--output=$tmp/taken" "$kernel" "$tmp/build" "$core"
taken=$tmp/taken
case $(uname -s) in MINGW*|MSYS*|CYGWIN*) taken=$(cygpath -m -- "$taken") ;; esac
says "$tmp/log" "cannot create $taken"
expect 2 "$tmp/log" --rules=3 "$kernel" "$tmp/build" "$core"
expect 2 "$tmp/log" --rules=1 "$kernel" "$tmp/build"
[ ! -e "$tmp/none" ] || fail "a refusal left an output directory"

# Lean has to prove every goal when the policy refuses the native checker.
# The caller reads the goals also then. They are there before Lean is looked
# for, so this needs none.
expect 0 "$tmp/log" --rules=1 "--output=$tmp/goals" --goals "$kernel" "$tmp/build" "$core"
printf '%s' '[{"code":"O0916","message":"the native checker is not allowed","notes":[]}]' > "$tmp/policy"
: > "$tmp/scripts"
ELAN_HOME=$tmp/none
export ELAN_HOME
expect 1 "$tmp/log" --rules=1 "--output=$tmp/second" --compile "--refused=$tmp/policy" \
    "--lean=$tmp/lean" "--scripts=$tmp/scripts" "$kernel" "$tmp/build" "$core"
says "$tmp/log" 'using the Lean profile for 11 remaining obligations'
says "$tmp/log" 'the native checker is not allowed'
says "$tmp/log" 'Lean fallback:'
cmp "$tmp/goals/goals.json" "$tmp/second/goals.json" || fail "no goals for a package that only Lean may prove"

# With a plan approval, losing Lean before the stage starts is a failed
# authentication. No proof run took place and there is no base to revoke.
approved="sha256:$(cat "$tmp/build")"
for mode in compile release; do
    set -- "--$mode" --message-format=json "--approved=$approved" "--lean=$tmp/lean" "--scripts=$tmp/scripts"
    if [ "$mode" = compile ]; then set -- "$@" "--refused=$tmp/policy"; fi
    expect 1 "$tmp/log" "$@" "--output=$tmp/$mode" "$kernel" "$tmp/build" "$core"
    says "$tmp/log" '"code":"K0007"'
    says "$tmp/log" "refused before the proof run: cannot authenticate the Lean kernel $approved"
    if grep -Eq 'kernel-recheck|proof stage authenticated|"code":"K0208"' "$tmp/log"; then
        fail "$mode reported a proof run before authenticating Lean"
    fi
done
echo "prove/stage-check.sh: passed"
