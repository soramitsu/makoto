#!/bin/sh
# Check admission against a real locked library, including private items.
set -eu
[ "$#" -ge 2 ] && [ "$#" -le 3 ] && [ -x "$1" ] && [ -x "$2" ] || exit 2
root=$(CDPATH='' cd "$(dirname "$0")/../../../../.." && pwd -P)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-admission.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" -eq 2 ]; then
    sh "$root/toolchain/learn/big/build.sh" "$1" "$tmp/layout" layout "$root/toolchain"
    set -- "$1" "$2" "$tmp/layout"
fi
[ -x "$3" ] || exit 2
export MAKOTO_SEED="$1" MAKOTO_PACKAGE="$2" MAKOTO_LAYOUT="$3"
dir="$tmp/scalar package"
lock="$tmp/source lock"
mkdir -p "$dir/src"
cat > "$dir/Kamotsu.toml" <<'TOML'
[package]
name = "scalar"
version = "0.1.0"
edition = "2027"
[toolchain]
makoto = "0.2.0"
[capabilities]
io = true
[library]
modules = ["origin", "scores"]
TOML
cat > "$dir/src/origin.mkt" <<'MKT'
pub fn cost(x: u32) -> u32 { x }
pub fn offset(x: u32) -> u32 { x / 2 }
MKT
cat > "$dir/src/scores.mkt" <<'MKT'
use origin::offset;

fn cost(x: u32) -> u32 { x / 3 }
fn local(x: u32) -> u32 { cost(x) }
fn imported(x: u32) -> u32 { offset(x) }
fn preview(x: u32) -> u32 {
    if false { origin::cost(x) } else { imported(x) }
}
fn indirect(x: u32) -> u32 { preview(x) }
fn shared(x: u32) -> u32 { imported(imported(x)) }
fn wide(x: u32) -> u64 { x as u64 }
fn signed(x: i32) -> i32 { x }
fn pair(x: u32, y: u32) -> u32 { x / 2 + y / 2 }
fn constant() -> u32 { 0 }
fn flag(x: u32) -> bool { x == 0 }
fn noisy(x: u32) -> u32 uses io { println(); x }
partial fn incomplete(x: u32) -> u32 { x }
fn guarded(x: u32) -> u32 requires x > 0 { x }
fn hidden(x: u32) -> u32 { if false { incomplete(x) } else { x } }
fn cycle(x: u32) -> u32 { if false { cycle(x) } else { x } }
fn looping(x: u32) -> u32 { while false { return 1; } x }
fn limited(x: u32) -> u32 {
    let mut y = x;
    for i in 18446744073709551614u64..18446744073709551615u64 { y = offset(y); }
    for j in 5u32..2u32 { y = origin::cost(y); }
    y
}
fn nested(x: u32) -> u32 {
    let mut y = x;
    for i in 0usize..256 {
        for j in 0u8..255u8 { y = offset(y); }
    }
    y
}
fn half(x: u32) -> u32 {
    let mut y = x;
    for i in 0usize..0x8000 { y = offset(y); }
    y
}
fn twice(x: u32) -> u32 { half(half(x)) }
fn thrice(x: u32) -> u32 { half(twice(x)) }
fn repeated(x: u32) -> u32 {
    let mut y = x;
    for i in 0usize..2 { y = half(y); }
    y
}
fn over(x: u32) -> u32 { for i in 0usize..65537 { } x }
fn dynamic(x: u32) -> u32 { for i in 0u32..x { } x }
fn computed(x: u32) -> u32 { for i in 0u32..offset(x) { } x }
fn host(x: u32) -> u32 {
    let mut data = [0u8; 1];
    let status = os_wipe(&mut data);
    x
}
fn via_test(x: u32) -> u32 { if false { smoke(); } x }
#[test]
fn smoke() { assert cost(6) == 2; }
MKT

# A negative admission case must not pass by failing to compile the fixture.
"$MAKOTO_PACKAGE" freeze "$dir" "$lock"
"$MAKOTO_PACKAGE" locked "$dir" "$lock" > "$tmp/frame"
"$MAKOTO_SEED" < "$tmp/frame" > "$tmp/program.c"

admit() {
    sh "$root/toolchain/learn/big/admit.sh" "$dir" "$lock" "$@"
}

accept() {
    printf 'eligible %s%s\n' "$1" "${2:+ with guide $2}" > "$tmp/expected"
    admit "$@" > "$tmp/out"
    cmp "$tmp/expected" "$tmp/out"
}

refuse() {
    if admit "$@" > "$tmp/out" 2> "$tmp/error" || [ -s "$tmp/out" ] || [ ! -s "$tmp/error" ]; then
        echo "Expected admission refusal for $*" >&2
        exit 1
    fi
}

accept scores::cost
accept scores::pair
accept scores::indirect
accept scores::shared scores::wide
# Include the outer 256 iterations and both calls to the same helper.
accept scores::nested scores::twice
accept scores::cost scores::limited
refuse scores::thrice
refuse scores::repeated
refuse scores::over
refuse scores::dynamic
refuse scores::computed
# Even an empty range cannot conceal a call to the objective.
refuse origin::cost scores::limited
refuse origin::offset scores::nested
# Same spelling, different declarations. Only the reached cost is excluded.
accept origin::cost scores::local
accept scores::cost scores::indirect
refuse scores::cost scores::local
refuse origin::cost scores::indirect
refuse origin::offset scores::imported
refuse origin::offset scores::indirect
refuse origin::cost origin::cost
refuse origin::cost scores::signed
refuse origin::cost scores::pair
refuse origin::cost scores::noisy
refuse origin::cost scores::missing
refuse origin::local
refuse scores::missing
refuse scores::noisy
refuse scores::incomplete
refuse scores::guarded
refuse scores::hidden
refuse scores::cycle
refuse scores::looping
refuse scores::host
refuse scores::via_test
refuse scores::smoke
refuse scores::constant
refuse scores::flag
refuse scores::cost extra arguments
refuse 'scores::cost()'
refuse scores::cost ''

# Use a small runner to exercise the linker separately from the solver.
# The original frame must compile even in each negative case.
printf 'mod score;\nfn main() {}\n#file score\nfn stub() {}\n' > "$tmp/runner"
link_frame() {
    "$MAKOTO_LAYOUT" --locked "$tmp/runner" "$@" < "$tmp/source"
}
no_link() {
    "$MAKOTO_SEED" < "$tmp/source" > /dev/null
    if link_frame "$@" > "$tmp/out" 2> "$tmp/error" || [ -s "$tmp/out" ] || [ ! -s "$tmp/error" ]; then
        echo "Expected the linker to reject $*" >&2
        exit 1
    fi
}
cp "$tmp/frame" "$tmp/source"
link_frame scores::cost scores::indirect > "$tmp/linked"
grep -Fq 'pub fn learn_probe_0(x: u32) -> u32 { cost(x) }' "$tmp/linked"
grep -Fq 'pub fn learn_probe_1(x: u32) -> u32 { indirect(x) }' "$tmp/linked"
no_link origin::cost scores::indirect
sed 's/fn main() {}/fn main() { assert true; }/' "$tmp/frame" > "$tmp/source"
no_link scores::cost
sed 's/fn shared(/fn learn_probe_0(/' "$tmp/frame" > "$tmp/source"
no_link scores::cost
sed 's/scores/score/g' "$tmp/frame" > "$tmp/source"
no_link score::cost

# Even a valid edit to a different module invalidates the package lock.
printf '\n// changed\n' >> "$dir/src/origin.mkt"
refuse scores::cost

# A fresh lock authenticates the bytes even when the program is ill-typed.
# Checking only the selected function would overlook this mismatch.
printf '\nfn wrong(x: u32) -> u32 { true }\n' >> "$dir/src/origin.mkt"
lock="$tmp/ill-typed.lock"
"$MAKOTO_PACKAGE" freeze "$dir" "$lock"
"$MAKOTO_PACKAGE" locked "$dir" "$lock" > "$tmp/frame"
if "$MAKOTO_SEED" < "$tmp/frame" > /dev/null 2>&1; then exit 1; fi
refuse scores::cost

# A sealed function can be restricted by its companion alone. The second
# objective stays eligible in all three otherwise compilable packages.
dir="$tmp/calibration"
example="$root/examples/learn-minimize"
mkdir -p "$dir/src"
cp "$example/Kamotsu.toml" "$dir/"
cp "$example/src/calibration.mkt" "$dir/src/"
printf '\nspec fn estimate(x: u128) -> u128 { x }\n' >> "$dir/src/calibration.mkt"
for mode in original partial precondition; do
    case $mode in
        original) edit='' ;;
        partial) edit='s/pub fn level/pub partial fn level/' ;;
        precondition) edit='s/-> u128$/-> u128 requires setting > 0/' ;;
    esac
    sed "$edit" "$example/src/calibration.spec.mkt" > "$dir/src/calibration.spec.mkt"
    lock="$tmp/$mode.lock"
    "$MAKOTO_PACKAGE" freeze "$dir" "$lock"
    accept calibration::alignment
    if [ "$mode" = original ]; then
        accept calibration::level
        refuse calibration::estimate
        refuse calibration::level calibration::estimate
    else
        refuse calibration::level
    fi
done

# Count the root in both limits. The chain grows the active stack.
# The wide graph finishes each leaf before visiting the next.
dir="$tmp/limits"
lock="$tmp/limits.lock"
mkdir -p "$dir/src"
sed 's/calibration/limits/g' "$example/Kamotsu.toml" > "$dir/Kamotsu.toml"
awk 'BEGIN {
    print "fn chain0(x: u32) -> u32 { x }"
    for (i = 1; i <= 64; i++)
        printf "fn chain%d(x: u32) -> u32 { chain%d(x) }\n", i, i - 1
    for (i = 0; i < 256; i++)
        printf "fn leaf%d(x: u32) -> u32 { x }\n", i
    for (k = 255; k <= 256; k++) {
        printf "fn star%d(x: u32) -> u32 { let mut y = x;\n", k
        for (i = 0; i < k; i++) printf "    y = leaf%d(y);\n", i
        print "    y\n}"
    }
}' > "$dir/src/limits.mkt"
"$MAKOTO_PACKAGE" freeze "$dir" "$lock"
accept limits::chain63
refuse limits::chain64
accept limits::star255
refuse limits::star256
echo 'Locked objective admission and guide checks passed.'
