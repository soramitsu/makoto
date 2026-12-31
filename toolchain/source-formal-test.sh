#!/bin/sh
# Independently exported S0 statements for call obligations with projected formals.
set -eu
if [ "$#" != 2 ]; then echo "usage: $0 DERIVE DRIVER" >&2; exit 2; fi
export LC_ALL=C
derive=$1
driver=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-formal.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
pkg=$work/frames
mkdir -p "$pkg/src"
cat > "$pkg/Kamotsu.toml" <<'SOURCE'
[package]
name = "frames"
version = "0.1.0"
edition = "2027"

[toolchain]
makoto = "0.2.0"
proof_profile = "makoto-linear/4"

[library]
modules = ["frames"]

[verification]
memory_safety = "required"
arithmetic_safety = "required"
functional_correctness = "required"
concurrency_safety = "required"
verified_dependencies = true
verified_codegen = false
allow_unproven_assumptions = false
SOURCE
cat > "$pkg/src/frames.spec.mkt" <<'SOURCE'
#[derive(Copy)]
pub struct Frame {
    pub used: usize,
    pub limit: usize,
}

#[derive(Copy)]
pub struct Outer {
    pub item: Frame,
    pub delta: usize,
}

spec fn count(x: Frame, y: int) -> int
    requires x.used as int + y <= 8
    requires x.limit <= 4
{
    x.used as int + y
}

pub fn record_advance(y: &mut Outer, x: usize) -> usize
    requires y.item.used <= 4 && x <= 4 && y.item.limit <= 4
    ensures result as int == count(old(y).item, x as int);
pub fn advance(y: &mut Frame, x: usize) -> usize
    requires y.used <= 4 && x <= 4 && y.limit <= 4
    ensures result as int == count(old(y), x as int)
    ensures y.used == result;

example advance(Frame { used: 3, limit: 4 } => Frame { used: 5, limit: 4 }, 2) == 5;
SOURCE
cat > "$pkg/src/frames.mkt" <<'SOURCE'
pub fn record_advance(y: &mut Outer, x: usize) -> usize {
    y.delta = y.item.used + x;
    y.delta
}
pub fn advance(y: &mut Frame, x: usize) -> usize {
    y.used += x;
    y.used
}
SOURCE
pin=$work/pin
wire=$work/receipt
check_archives() {
    "$driver" lock "$pkg" > "$work/lock"
    printf 'makoto-seed/1 sha256:%s\n' "$1" | cmp - "$work/lock"
    printf 'makoto-source-model/55 archive-coverage-v272 sha256:%s sha256:%s sha256:%s 12\n' \
        "$1" "$2" "$2" > "$pin"
    for mode in ordinary published; do
        "$derive" export-model-v1 "$pkg" "$pin" "--$mode" > "$work/$mode"
        test "$(shasum -a 256 < "$work/$mode" | cut -c1-64)" = "$2"
    done
    cmp "$work/ordinary" "$work/published"
}
refuse() {
    status=0
    expected=$1
    shift
    "$derive" "$@" > "$work/refused" 2> "$work/err" || status=$?
    test "$status" = "$expected"
    test ! -s "$work/refused"
}
check_archives b5e64ce74028f8d62fe4abaf93b826c8ce7b972007302639cc67c95fd83d11c3 \
    04692d42ae5755a7b882256221eb9aa4f8b7058be78b91f54f522233f0f873d6
sed 's@model/55 archive-coverage-v272@model/51 archive-coverage-v264@' "$pin" > "$work/old"
refuse 1 export-model-v1 "$pkg" "$work/old" --ordinary

# Both projections refer to the incoming record.
# The call target uses the same names in reverse argument order.
"$derive" source-model-v55 "$pkg" "$pin" > "$work/report"
grep -q '^total 12 .* open 0$' "$work/report"
"$derive" source-model-candidate-v55 "$pkg" "$work/lock" > "$work/candidate"
cmp "$pin" "$work/candidate"
"$derive" issue-model-selections-v55 "$pkg" "$pin" > "$wire"
test "$(wc -l < "$wire")" -eq 12
check=source-model-selections-v55
for action in build build-checked; do
    "$derive" "$check" "$pkg" "$pin" "$wire" "--$action" > "$work/proved.c"
    "$driver" "$action-locked" "$pkg" "$work/lock" > "$work/locked.c"
    cmp "$work/locked.c" "$work/proved.c"
    "${CC:-cc}" -std=c11 -Werror=return-type -Werror=incompatible-pointer-types -DMAKOTO_TEST "$work/proved.c" -o "$work/test"
    "$work/test"
done
for edit in '1s/"method":[0-9][0-9]*}/"method":0}/' '1d' '1p'; do
    sed "$edit" "$wire" > "$work/changed"
    refuse 1 "$check" "$pkg" "$pin" "$work/changed" --build-checked
done

spec=$pkg/src/frames.spec.mkt
cp "$spec" "$work/original"
# The weaker precondition now allows y.used = 5
# and x = 4. The call now exceeds its specified limit.
sed 's/requires y.used <= 4/requires y.used <= 5/' "$work/original" > "$spec"
refuse 1 "$check" "$pkg" "$pin" "$wire" --build
check_archives ff0c3d153f529a008c59912359c595ca3b2992f892b4a57e7f24e0cc15202543 \
    51bb178eb178d682587c2a0a29862a98a7a897588f2679c6f4ca273a6250d443
rc=0
"$derive" source-model-v55 "$pkg" "$pin" > "$work/report" || rc=$?
test "$rc" = 3
grep -Fxq 'open frames::advance#d.spec_wf.1' "$work/report"
grep -q '^total 12 .* open 1$' "$work/report"
refuse 3 source-model-candidate-v55 "$pkg" "$work/lock"
refuse 1 issue-model-selections-v55 "$pkg" "$pin"
refuse 1 "$check" "$pkg" "$pin" "$wire" --build-checked

# A wrong record type, a duplicate formal and a new binder in a
# projected clause must all stop rendering before a candidate exists.
for edit in 's/count(old(y).item,/count(old(y),/' \
    's/x: Frame, y: int/x: Frame, x: int/' \
    's/requires x.used as int/requires forall |j in 0..x.limit| x.used as int/'; do
    sed "$edit" "$work/original" > "$spec"
    "$driver" lock "$pkg" > "$work/lock"
    refuse 1 source-model-candidate-v55 "$pkg" "$work/lock"
done
echo 'Verified projected preconditions and rejected lost requirements and invalid bindings.'
