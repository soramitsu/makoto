#!/usr/bin/env bash
# Run the production driver with the audited checker on the recorded calls of
# kernel_cases. The replies and step counts of the fixture come from the Rust
# interpreter of revision 48cecfbf.
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd -P)
root=$(cd "$here/../../../.." && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/verdict-cases.XXXXXXXX")
work=$(cd "$work" && pwd -P)
trap 'rm -r "$work"' EXIT
trap 'exit 1' INT TERM HUP
. "$here/production/tools.sh"
. "$here/core_decoder/build.sh"

# One program holds the driver and its changed copies, audited_0 to audited_7.
# A second one runs the driver in an interpreter with changed limit tests.
driver=$root/toolchain/nativeproof/np_audited.mkt
part=$here/production/host/verdict.mkt.in
cat "$driver" "$part" > "$work/audited_0.mkt"
copies=("audited_0=$work/audited_0")
count=0
{
    cat <<'MAKOTO'
use std::decimal::canonical_u64;
use std::file_args::path_argument;
use std::file_args::read_argument;
fn run() -> Option<()> uses env, fs, alloc, io {
    let core = read_argument(1,16777216)?;
    let text = read_argument(2,16777216)?;
    let copy_number = path_argument(3)?;
    let which = canonical_u64(&copy_number)?;
MAKOTO
    while IFS=$'\t' read -r before after; do
        count=$((count+1))
        production_change "$driver" "$before" "$after" | cat - "$part" > "$work/audited_$count.mkt"
        copies+=("audited_$count=$work/audited_$count")
        echo "    if which == $count { return audited_$count::verdicts(&core,&text); }"
    done < "$here/runtime_refinement/changes.tsv"
    cat <<'MAKOTO'
    audited_0::verdicts(&core,&text)
}
fn main() -> u8 uses env, fs, alloc, io {
    let done = run();
    match done { Some(_) => 0, None => { eprint_bytes(b"verdict: refused\n"); 1 }, }
}
MAKOTO
    [[ $count == 7 ]] || exit 1
} > "$work/verdict.mkt"
build() {
    local seed
    seed=$(production_seed)
    MAKOTO_SEED=$seed sh "$here/production/build.sh" "$work/verdict.mkt" "$@" "${copies[@]}" >&2
}
if [[ -z ${VERDICT_DRIVER:-} ]]; then
    build "$work/driver"
    VERDICT_DRIVER=$work/driver
fi
if [[ -z ${VERDICT_LIMITS:-} ]]; then
    exec_source=$root/toolchain/interp/int_exec.mkt
    [[ $(grep -Fc 'if x.steps > x.max_steps {' "$exec_source") == 2 ]] || exit 1
    [[ $(grep -Fc 'if bounded && x.depth >= x.max_call_depth {' "$exec_source") == 1 ]] || exit 1
    sed -e 's/if x\.steps > x\.max_steps {/if x.steps >= x.max_steps {/' \
        -e 's/if bounded && x\.depth >= x\.max_call_depth {/if bounded \&\& x.depth > x.max_call_depth {/' \
        "$exec_source" > "$work/int_exec.mkt"
    build "$work/limits" "int_exec=$work/int_exec"
    VERDICT_LIMITS=$work/limits
fi

# The recorded calls. Each runs with the usual limits, with exactly the steps
# that it needs, with one step less and with one frame. The checker calls a
# function only for a product that its short sums cannot hold. That function
# calls another one, so such a call is refused with two frames and accepted
# with three.
if [[ -z ${KERNEL_CASES:-} ]]; then
    build_kernel_tool kernel_cases
    KERNEL_CASES=$work/kernel_cases/target/debug/kernel_cases
fi
{
    "$KERNEL_CASES" vectors
    for file in "$here"/kernel_cases/matrices/*.json; do "$KERNEL_CASES" matrix "$file"; done
} > "$work/cases"
(cd "$work" && grep '  cases$' "$here/kernel_cases/fixture/expected.sha256" | shasum -a 256 -c - >&2)
awk 'NR % 2' "$work/cases" | paste -d '\t' - "$here/kernel_cases/fixture/response.jsonl" |
    sed -n 's/^{"op":"contradiction","weights":\[\([0-9,]*\)\],"columns":\([0-9]*\),"cells":\[\([0-9,]*\)\]}	{"digits":null,"ok":\([a-z]*\),"steps":\([0-9]*\)}$/\2 \1- \3- \4 \5/p' |
    awk -v calls="$work/calls" -v expected="$work/expected" '
        BEGIN { print "limits 10000000 2000" > expected }
        function nested(columns, weights, cells,   w, c, rows, row, at, k) {
            rows = split(weights, w, ",")
            split(cells, c, ",")
            for (row = 0; row < rows; row++) for (at = 0; at < columns; at++) {
                k = 3 * (row * columns + at) + 1
                if (w[row+1]+0 && (c[k+1]+0 || c[k+2]+0) &&
                    (c[k+2]+0 || c[k+1]+0 > 4294967295 || w[row+1]+0 > 65535)) return 1
            }
            return 0
        }
        {
            sub(/-$/, "", $2)
            sub(/-$/, "", $3)
            call = $1 "/" $2 "/" $3
            verdict = $4 == "true" ? 1 : 0
            print call "/-/-" > calls
            print verdict " 0 " $5 " 0" > expected
            print call "/" $5 "/-" > calls
            print verdict " 0 " $5 " 0" > expected
            print call "/" ($5-1) "/-" > calls
            print "2 2 " $5 " 0" > expected
            print call "/-/1" > calls
            if (nested($1, $2, $3)) {
                deep++
                print "2 3" > expected
                print call "/-/2" > calls
                print "2 3" > expected
                print call "/-/3" > calls
            }
            print verdict " 0 " $5 " 0" > expected
        }
        # Both kinds have to occur.
        END { exit NR != 5 || !deep || deep == NR }'
production_kernel_core "$work/arithmetic.core"
# The steps before the refused frame are not recorded, so that row is cut.
answer() { "$1" "$work/arithmetic.core" "$work/calls" "$2" | sed 's/^2 3 .*/2 3/'; }
answer "$VERDICT_DRIVER" 0 > "$work/observed"
diff "$work/expected" "$work/observed"
for ((copy=1; copy<=7; copy++)); do
    answer "$VERDICT_DRIVER" "$copy" > "$work/$copy.observed"
    if [[ $(wc -l < "$work/$copy.observed") != $(wc -l < "$work/expected") ]] ||
            cmp -s "$work/expected" "$work/$copy.observed"; then
        echo "Unobserved change $copy of the driver" >&2
        exit 1
    fi
done
answer "$VERDICT_LIMITS" 0 > "$work/limits.observed"
# Both changed tests show: five exact step counts and each call that needs
# one frame more than it gets.
shown=$(diff "$work/expected" "$work/limits.observed" | grep -c '^<' || true)
[[ $shown == $((5 + $(grep -c '/2$' "$work/calls"))) ]] || {
    echo "The changed limit tests show in $shown answers" >&2
    exit 1
}
# Any other program is refused before it runs.
sed 's/"add_product"/"add_produce"/' "$work/arithmetic.core" > "$work/other.core"
if cmp -s "$work/arithmetic.core" "$work/other.core" ||
        "$VERDICT_DRIVER" "$work/other.core" "$work/calls" 0 > "$work/out" 2> "$work/err"; then
    echo 'Accepted another program as the audited checker' >&2
    exit 1
fi
[[ ! -s $work/out ]] || exit 1
grep -qx 'not the audited checker' "$work/err"
echo "Matched $(grep -c / "$work/calls") calls with the recorded verdicts and step counts. Distinguished 7 changes of the driver and both changed limit tests."
