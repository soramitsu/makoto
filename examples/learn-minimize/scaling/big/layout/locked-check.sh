#!/bin/sh
# Search a frozen library with private entry points in different modules.
set -eu
if [ "$#" -ne 3 ] || [ ! -x "$1" ] || [ ! -x "$2" ] || [ ! -x "$3" ]; then
    echo "usage: $0 SEED PACKAGE CHECKED" >&2
    exit 2
fi
seed=$1 package=$2 checked=$3
root=$(CDPATH='' cd "$(dirname "$0")/../../../../.." && pwd -P)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-locked-search.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
dir="$tmp/locked library"
lock="$tmp/source lock"
mkdir -p "$dir/src"
cat > "$dir/Kamotsu.toml" <<'TOML'
[package]
name = "landscape"
version = "0.1.0"
edition = "2027"
[toolchain]
makoto = "0.2.0"
[library]
modules = ["pivot", "bowl"]
TOML
cat > "$dir/src/pivot.mkt" <<'MKT'
pub fn square(x: i32) -> i64 {
    if x == 7 { return -1; }
    let mut delta = x as i64;
    for i in 0usize..3 { delta -= 1; }
    delta * delta
}

fn guess(x: i32) -> u64 {
    if x == 0 { return 1u64 / (x as u64); }
    if x == -1 {
        let value = square(7);
        return (value + 1) as u64;
    }
    let mut delta = x as i64;
    for i in 0u8..2u8 {
        for j in 0usize..2 { delta += 1; }
    }
    if delta < 0 { return (-delta) as u64; }
    delta as u64
}
MKT
cat > "$dir/src/pivot.spec.mkt" <<'MKT'
pub fn square(x: i32) -> i64
    ensures result >= 0;
MKT
cat > "$dir/src/bowl.mkt" <<'MKT'
fn loss(x: i32) -> i64 { pivot::square(x) }
MKT

"$package" freeze "$dir" "$lock"
"$package" locked "$dir" "$lock" > "$tmp/frame"
if command -v sha256sum >/dev/null 2>&1; then
    digest=$(sha256sum < "$tmp/frame")
else
    digest=$(shasum -a 256 < "$tmp/frame")
fi
model="selfhost-source-sha256:${digest%% *}"
build() {
    MAKOTO_PACKAGE="$package" MAKOTO_CHECKED="$checked" \
        sh "$root/toolchain/learn/big/build.sh" "$seed" "$1" search-locked "$dir" "$lock" bowl::loss pivot::guess
}
build "$tmp/search"
"$package" locked "$dir" "$lock" > "$tmp/after"
cmp "$tmp/frame" "$tmp/after"

fail() {
    echo "$*" >&2
    cat "$tmp/error" "$tmp/out" >&2
    exit 1
}
expect() {
    grep -Fq "$1" "$tmp/out" || fail "Missing $1"
}
run() {
    wanted=$1
    shift
    status=0
    "$tmp/search" --item bowl::loss --json --at-most 0 "$@" </dev/null \
        > "$tmp/out" 2> "$tmp/error" || status=$?
    [ "$status" -eq "$wanted" ] && [ ! -s "$tmp/error" ] || fail "Expected status $wanted for $*"
    expect '"item":"bowl::loss","teacher_model":"'"$model"'","input_types":["i32"],"output_type":"i64"'
}

# The guide predicts zero at -4, but only the squared distance to 3 is
# measured. A single probe must miss the target despite two predictions.
printf '%s\n' '[[3],[-4]]' > "$tmp/rows"
first='{"index":1,"input":["-4"],"value":"49"}'
second='{"index":0,"input":["3"],"value":"0"}'
run 1 --guide pivot::guess --inputs "$tmp/rows" --probes 1 --save "$tmp/part"
expect '"observations":['"$first"']'
expect '"best":{"input":["-4"],"value":"49","index":1},"evaluations":1,"resumed":null'
expect '"stop":"budget","at_most":"0","target_met":false'
expect '"guide":{"item":"pivot::guess","evaluations":2,"minimizer":["-4"],"proposals":1,"improvements":0}'
grep -Fq "$model" "$tmp/part" || fail 'Missing frozen source identity in checkpoint'

# A changed helper invalidates the lock. The previously built executable
# still rechecks its saved winner and measures the original minimum.
sed 's/0usize\.\.3 /0usize..5 /' "$dir/src/pivot.mkt" > "$tmp/changed"
if cmp -s "$dir/src/pivot.mkt" "$tmp/changed"; then fail 'Missed helper edit'; fi
mv "$tmp/changed" "$dir/src/pivot.mkt"
if build "$tmp/stale" > "$tmp/out" 2> "$tmp/error" ||
   [ -e "$tmp/stale" ] || [ -s "$tmp/out" ] || [ ! -s "$tmp/error" ]; then
    fail 'Expected rejection of stale source lock without an executable'
fi
run 0 --guide pivot::guess --inputs "$tmp/rows" --probes 1 --resume "$tmp/part" --save "$tmp/part"
expect '"observations":['"$first,$second"']'
expect '"best":{"input":["3"],"value":"0","index":0},"evaluations":1'
expect '"resumed":{"observations":1,"outside_domain":0,"rechecks":1}'
expect '"stop":"target","at_most":"0","target_met":true'
run 0 --guide pivot::guess --inputs "$tmp/rows" --probes 2 --save "$tmp/whole"
expect '"evaluations":2,"resumed":null'
cmp "$tmp/whole" "$tmp/part"

# An invalid helper postcondition and a division by zero each consume a
# prediction. Only the successful prediction can rank a candidate.
printf '%s\n' '[[-1],[3],[0]]' > "$tmp/mixed"
run 0 --guide pivot::guess --inputs "$tmp/mixed" --probes 1
expect '"observations":[{"index":1,"input":["3"],"value":"0"}]'
expect '"evaluations":1,"resumed":null'
expect '"guide":{"item":"pivot::guess","evaluations":3,"minimizer":["3"],"proposals":1,"improvements":0}'

# With no predictions the solver must still measure both rows. Compare
# uninterrupted and resumed histories without prescribing the first row.
printf '%s\n' '[[-1],[0]]' > "$tmp/failed"
unranked='"guide":{"item":"pivot::guess","evaluations":2,"minimizer":null,"proposals":0,"improvements":0}'
run 1 --guide pivot::guess --inputs "$tmp/failed" --probes 1 --save "$tmp/one"
expect '"evaluations":1,"resumed":null'
expect '"stop":"budget"'
expect "$unranked"
run 1 --guide pivot::guess --inputs "$tmp/failed" --probes 1 --resume "$tmp/one" --save "$tmp/one"
expect '"evaluations":1,"resumed":{"observations":1,"outside_domain":0,"rechecks":1}'
expect "$unranked"
run 1 --guide pivot::guess --inputs "$tmp/failed" --probes 2 --save "$tmp/both"
expect '{"index":0,"input":["-1"],"value":"16"}'
expect '{"index":1,"input":["0"],"value":"9"}'
expect '"best":{"input":["0"],"value":"9","index":1},"evaluations":2'
expect '"stop":"exhausted"'
expect "$unranked"
cmp "$tmp/one" "$tmp/both"

# The first box prediction fails at the origin. The valid objective
# measurement still consumes the single probe and survives in the report.
run 1 --guide pivot::guess --bounds '[[-1,1]]' --probes 1
expect '"observations":[{"index":null,"input":["0"],"value":"9"}]'
expect '"evaluations":1,"resumed":null'
expect '"guide":{"item":"pivot::guess","evaluations":1,"minimizer":null,"proposals":0,"improvements":0}'

# A later failure at -1 keeps the estimate at -2. It cannot prevent
# either -1 or 0 from being measured by the objective.
run 1 --guide pivot::guess --bounds '[[-4,0]]' --probes 3
expect '"best":{"input":["0"],"value":"9","index":null},"evaluations":3'
expect '"guide":{"item":"pivot::guess","evaluations":2,"minimizer":["-2"],"proposals":0,"improvements":0}'

# The same private objective also works without the guide or a saved pool.
run 0 --bounds '[[2,4]]' --probes 1
expect '"best":{"input":["3"],"value":"0","index":null},"evaluations":1'
expect '"target_met":true,"guide":null'

# A helper that violates its companion must fail the entire measurement.
# Retain the first valid row. Never save the invalid cost as a new minimum.
run 1 --bounds '[[6,6]]' --probes 1 --save "$tmp/valid"
expect '"observations":[{"index":null,"input":["6"],"value":"9"}]'
status=0
"$tmp/search" --item bowl::loss --json --bounds '[[6,8]]' --probes 3 \
    --resume "$tmp/valid" --save "$tmp/valid" > "$tmp/out" 2> "$tmp/error" || status=$?
[ "$status" -eq 101 ] && [ ! -s "$tmp/out" ] && grep -q 'Makoto runtime check failed' "$tmp/error" ||
    fail 'Expected a checked evaluation failure'
sed -n '/^"observations": \[$/,/^\],$/p' "$tmp/valid" > "$tmp/retained"
cmp "$tmp/retained" - <<'EXPECTED'
"observations": [
{"input":["6"],"value":"9"}
],
EXPECTED
# The initial cost at 6 succeeds. The guide can evaluate this entire
# box, but a later measurement at 7 must still abort the parent.
status=0
"$tmp/search" --item bowl::loss --guide pivot::guess --json --bounds '[[4,8]]' --probes 5 \
    > "$tmp/out" 2> "$tmp/error" || status=$?
[ "$status" -eq 101 ] && [ ! -s "$tmp/out" ] && grep -q 'Makoto runtime check failed' "$tmp/error" ||
    fail 'Expected a failed measurement with a live guide'

# The compiler can start a second thread even for an unused record.
# Refuse that entry point before checking any of the process hooks.
printf '%s\n' 'struct Wide { bytes: [u8;16384], }' 'fn main() {}' | "$checked" > "$tmp/wide.c"
if sh "$root/toolchain/learn/big/bind.sh" "$tmp/wide.c" "$tmp/bound.c" --guide 2> "$tmp/error" ||
   ! grep -q 'single-threaded Makoto entry point' "$tmp/error"; then
    fail 'Expected refusal of a threaded guide runner'
fi
echo 'Locked scalar search, guide accounting, resume, runtime checks and stale lock refusals passed.'
