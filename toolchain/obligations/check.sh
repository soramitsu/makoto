#!/bin/sh
# Check the obligation generator.
#   check.sh COMPILER [PART ...]
# The parts are programs, goldens, stored, rules, cases, pins, refused, tools and
# support. All of them run by default. Set KEEP to a directory to keep the programs
# between runs, and OPTIMIZE for their C compiler flags.
#
# golden/NAME holds the definitions, goals and digests of cases/NAME.core.
# They come from crates/ukehi/tests/golden. stored.txt gives digests for the
# eight programs in crates/makoto-core/tests/golden.
set -eu
compiler=${1:?usage: check.sh COMPILER [PART ...]}
shift
[ "$#" -gt 0 ] || set -- programs goldens stored rules cases pins refused tools support
root=$(CDPATH='' cd "$(dirname "$0")/../.." && pwd -P)
here=$root/toolchain/obligations
cores=$root/crates/makoto-core/tests/golden
tmp=$(mktemp -d "${TMPDIR:-/tmp}/obligations.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
bin=${KEEP:-$tmp/bin}
mkdir -p "$bin"
fail() { echo "obligations: $*" >&2; exit 1; }
sum() { shasum -a 256 "$1" | cut -d ' ' -f 1; }

shared="toolchain/core/wire toolchain/core/declarations toolchain/core/execution toolchain/core/specs toolchain/image/image toolchain/image/core_ids toolchain/image/core_types toolchain/validate/val_print"
generator="ob_term ob_class ob_names ob_world ob_render ob_spec ob_linked ob_defs ob_state ob_wd ob_same ob_host ob_init ob_place ob_call ob_exec ob_profile ob_ledger ob_items ob_goals ob_report"
support="ob_scripts ob_closed ob_case ob_datatypes ob_bodies ob_copy ob_alpha ob_schemas ob_unfold ob_big ob_equations ob_induction ob_ground ob_interval ob_footprint ob_context ob_range"
proofs="toolchain/nativeproof/np_map toolchain/nativeproof/np_term toolchain/nativeproof/np_goal toolchain/nativeproof/np_num"
standard="bytes decimal json sha256 byte_writer little_endian hex json_value json_string utf8 json_object json_text byte_index file_args file_buffer file_snapshot path fs"
program() {
    name=$1 main=$2
    shift 2
    [ -x "$bin/$name" ] || (cd "$root" && sh toolchain/build-tool.sh "$compiler" "$main" "$bin/$name" --tests "$bin/$name-tests" --std "$standard" -- "$@")
}
modules() { for m do printf 'toolchain/obligations/%s ' "$m"; done; }

# shellcheck disable=SC2046
part_programs() {
    program core-obligations toolchain/obligations/main.mkt $shared $(modules $generator)
    program assemble toolchain/obligations/assemble.mkt $shared toolchain/validate/val_asm
    program cases toolchain/obligations/cases.mkt $shared toolchain/validate/val_asm $(modules ob_case $generator)
}

# The operations that transform goals, proof scripts and closed tests.
# shellcheck disable=SC2046
part_tools() {
    program steps toolchain/obligations/steps.mkt $shared toolchain/validate/val_asm $proofs $(modules $generator $support)
}
part_support() {
    "$bin/steps-tests" || fail "a test in a module failed"
    "$bin/steps" "$here/cases/steps.cases" || fail "steps.cases failed"
}

part_goldens() {
    n=0
    for core in "$here"/cases/*.core; do
        name=$(basename "$core" .core)
        "$bin/assemble" "$core" > "$tmp/core.json" || fail "$name does not assemble"
        "$bin/core-obligations" --definitions "$tmp/core.json" > "$tmp/Defs.lean" || fail "$name: definitions"
        "$bin/core-obligations" --goals "$tmp/core.json" > "$tmp/Goals.lean" || fail "$name: goals"
        "$bin/core-obligations" --digests "$tmp/core.json" > "$tmp/goals.txt" || fail "$name: digests"
        for f in Defs.lean Goals.lean goals.txt; do
            cmp "$here/golden/$name/$f" "$tmp/$f" || fail "$name/$f differs"
        done
        n=$((n+1))
    done
    [ "$n" = 16 ] || fail "$n golden programs instead of 16"
    echo "obligations: 16 golden programs are identical"
}

# stored.txt: NAME DEFINITIONS-DIGEST GOALS SHA256-OF-THE-DIGEST-LIST
part_stored() {
    while read -r name definitions goals list; do
        "$bin/core-obligations" --digests "$cores/$name.core.json" > "$tmp/goals.txt" || fail "$name is refused"
        "$bin/core-obligations" --definitions "$cores/$name.core.json" > "$tmp/Defs.lean"
        [ "$(sum "$tmp/Defs.lean")" = "$definitions" ] || fail "$name: definitions differ"
        [ "$(grep -c '^G' "$tmp/goals.txt" || :)" = "$goals" ] || fail "$name: number of goals differs"
        [ "$(sum "$tmp/goals.txt")" = "$list" ] || fail "$name: digests differ"
        echo "obligations: $name has its $goals goals"
    done < "$here/stored.txt"
}

# A program of the first language edition has the same goals under rules 2.
# Only their digests change, because a digest names the rule set.
part_rules() {
    for core in "$here"/cases/*.core "$cores"/*.core.json; do
        case "$core" in
            *.core) "$bin/assemble" "$core" > "$tmp/core.json" ;;
            *) cp "$core" "$tmp/core.json" ;;
        esac
        for rules in 1 2; do
            "$bin/core-obligations" --rules=$rules --archive "$tmp/core.json" > "$tmp/archive$rules" || fail "$core: rules $rules"
            "$bin/core-obligations" --rules=$rules --digests "$tmp/core.json" > "$tmp/digests$rules"
        done
        cmp "$tmp/archive1" "$tmp/archive2" || fail "$core: the goals depend on the rule set"
        for rules in 1 2; do sed 's/ sha256:[0-9a-f]*//' "$tmp/digests$rules" > "$tmp/ids$rules"; done
        cmp "$tmp/ids1" "$tmp/ids2" || fail "$core: the obligations depend on the rule set"
        grep '^G' "$tmp/digests1" > "$tmp/g1" || continue
        grep '^G' "$tmp/digests2" > "$tmp/g2"
        ! grep -qxF -f "$tmp/g1" "$tmp/g2" || fail "$core: a digest does not name the rule set"
    done
    echo "obligations: rules 1 and 2 agree on every program of the first edition"
}

part_cases() {
    "$bin/core-obligations-tests" || fail "a test in a module failed"
    for f in "$here"/cases/rules?.cases; do "$bin/cases" "$f" || fail "$(basename "$f") failed"; done
}

part_pins() {
    want=$(sed -n 's/.*cat(&mut out,b"\([0-9a-f]\{64\}\)").*/\1/p' "$here/ob_goals.mkt")
    [ "$(sum "$root/formal/lean/Makoto/Prelude.lean")" = "$want" ] || fail "the pinned prelude digest is stale"
    "$bin/core-obligations" --archive "$cores/norito.core.json" > "$tmp/norito"
    [ "$(sum "$tmp/norito")" = 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c ] || fail "the Norito archive differs"
    echo "obligations: the prelude digest and the Norito archive match their pins"
}

# A refused program prints nothing on standard output.
part_refused() {
    printf '%s\n' '(package p) (fn main::f ((a-b u8)) () (requires (> (lift a-b) 0)) (do (assert true) (return)))' > "$tmp/bad.core"
    "$bin/assemble" "$tmp/bad.core" > "$tmp/bad.json"
    for form in --json --digests --archive --goals --definitions --ledger; do
        if "$bin/core-obligations" $form "$tmp/bad.json" > "$tmp/out" 2> "$tmp/err"; then fail "a name outside the alphabet is accepted"; fi
        [ ! -s "$tmp/out" ] || fail "$form prints part of a refused list"
        grep -q 'U0001' "$tmp/err" || fail "$form does not name the refusal"
        grep -q 'main::f' "$tmp/err" || fail "$form does not name the item"
    done
    echo "obligations: refusals print no part of a list"
}

for part do
    case "$part" in
        programs|goldens|stored|rules|cases|pins|refused|tools|support) "part_$part" ;;
        *) fail "unknown part $part" ;;
    esac
done
