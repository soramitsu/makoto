#!/bin/sh
# Independently exported S0 statements for record-valued lemma locals.
set -eu
if [ "$#" != 2 ]; then echo "usage: $0 DERIVE DRIVER" >&2; exit 2; fi
export LC_ALL=C
derive=$1
driver=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-lemma-record.XXXXXXXX")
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
    pub marks: [u8; 3],
}

spec fn snapshot(x: Frame) -> Frame {
    Frame { used: x.used, marks: x.marks }
}

pub fn count(x: Frame) -> usize
    ensures result == x.used;
SOURCE
cat > "$pkg/src/frames.mkt" <<'SOURCE'
pub fn count(x: Frame) -> usize { x.used }
SOURCE
cat > "$pkg/src/frames.proof.mkt" <<'SOURCE'
lemma view(x: Frame)
    ensures snapshot(x).used == x.used
{
    let prior = snapshot(x);
    if x.used == 0 {
        assert prior.used == x.used;
    } else if x.used == 1 {
        assert prior.marks == x.marks;
    } else {
        assert prior.used == x.used;
    }
    let after = snapshot(prior);
    assert after.marks == prior.marks;
}
SOURCE
pin=$work/pin
wire=$work/receipt
check_archives() {
    "$driver" lock "$pkg" > "$work/lock"
    printf 'makoto-seed/1 sha256:%s\n' "$1" | cmp - "$work/lock"
    printf 'makoto-source-model/48 archive-coverage-v258 sha256:%s sha256:%s sha256:%s 7\n' \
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
check_archives 2193d0e70272c5333916dec349bc9258c54573c754e296d71afa92d2182d14bb \
    497d5bb5cd3831a27f8d1bf51a406ff77375ceffca240545239680b2921626a7
sed 's@model/48 archive-coverage-v258@model/45 archive-coverage-v252@' "$pin" > "$work/old"
refuse 1 export-model-v1 "$pkg" "$work/old" --ordinary
rc=0
"$derive" archive-coverage-v250 "$work/ordinary" "$(cut -d: -f3 "$pin" | cut -d' ' -f1)" > "$work/prior" || rc=$?
test "$rc" = 3
grep -q '^total 7 .* open 5$' "$work/prior"
"$derive" source-model-v48 "$pkg" "$pin" > "$work/report"
grep -q '^total 7 .* copied_projections 1 copied_locals 4 .*open 0$' "$work/report"
"$derive" source-model-candidate-v48 "$pkg" "$work/lock" > "$work/candidate"
cmp "$pin" "$work/candidate"
"$derive" issue-model-selections-v48 "$pkg" "$pin" > "$wire"
test "$(wc -l < "$wire")" -eq 7
awk -F '"' '/"method":107[01]}$/ {print "open", $12}' "$wire" > "$work/new"
grep '^open ' "$work/prior" | cmp - "$work/new"
check=source-model-selections-v48
for action in build build-checked; do
    "$derive" "$check" "$pkg" "$pin" "$wire" "--$action" > "$work/proved.c"
    "$driver" "$action-locked" "$pkg" "$work/lock" > "$work/locked.c"
    cmp "$work/locked.c" "$work/proved.c"
    "${CC:-cc}" -std=c11 -Werror=return-type -Werror=incompatible-pointer-types -DMAKOTO_TEST "$work/proved.c" -o "$work/test"
    "$work/test"
done
for edit in 's/"method":1070}/"method":1071}/' 's/"method":1071}/"method":1070}/' \
    's/"method":1071}/"method":01071}/' '1d'; do
    sed "$edit" "$wire" > "$work/changed"
    refuse 1 "$check" "$pkg" "$pin" "$work/changed" --build-checked
done

# Mutate both the proposition and its source identity. Reissue neither
# a selection nor a candidate when the joined assertion is false.
proof=$pkg/src/frames.proof.mkt
sed 's/after.marks == prior.marks/after.marks != prior.marks/' "$proof" > "$work/mutated"
cp "$work/mutated" "$proof"
refuse 1 "$check" "$pkg" "$pin" "$wire" --build
check_archives 33955b05c16c736ba691f26b0545e991e3c1bd11697e8b672ec9cf02e971079f \
    efe37120b5aac3ac5baa48fc90c52d2917580542cc7d76abb16f929f16708411
rc=0
"$derive" source-model-v48 "$pkg" "$pin" > "$work/report" || rc=$?
test "$rc" = 3
grep -Fxq 'open frames::view#s7.assert.1' "$work/report"
grep -q '^total 7 .* open 1$' "$work/report"
refuse 3 source-model-candidate-v48 "$pkg" "$work/lock"
refuse 1 issue-model-selections-v48 "$pkg" "$pin"
refuse 1 "$check" "$pkg" "$pin" "$wire" --build-checked
echo 'Verified lemma record bindings through a branch join and rejected the false assertion.'
