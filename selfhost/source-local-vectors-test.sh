#!/bin/sh
# The same pair of definitions is checked alone and in a package with
# more than 64 KiB of declarations. S0 exported both ordered archives.
set -eu
if [ "$#" != 2 ]; then echo "usage: $0 DERIVE DRIVER" >&2; exit 2; fi
export LC_ALL=C
derive=$1
driver=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-local-vectors.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
pkg=$work/labels
src="$pkg/src"
mkdir -p "$src"
cat > "$pkg/Kamotsu.toml" <<'SPEC'
[package]
name = "labels"
version = "0.1.0"
edition = "2027"

[toolchain]
makoto = "0.2.0"
proof_profile = "makoto-linear/4"

[library]
modules = ["labels", "counts"]
SPEC
cat > "$src/labels.spec.mkt" <<'SPEC'
pub enum Kind { Full, Small, Other }
spec fn digit(c: u8, kind: Kind) -> u8 {
    if 65 <= c && c <= 90 {
        (c - 65) as u8
    } else if 97 <= c && c <= 122 {
        (c - 71) as u8
    } else if 48 <= c && c <= 57 {
        (c + 4) as u8
    } else if kind != Kind::Small {
        if c == 43 { 62 } else if c == 47 { 63 } else { 64 }
    } else {
        if c == 45 { 62 } else if c == 95 { 63 } else { 64 }
    }
}
pub fn value(c: u8, kind: Kind) -> u8
    ensures result == digit(c, kind);
SPEC
cat > "$src/labels.mkt" <<'SPEC'
pub fn value(c: u8, kind: Kind) -> u8 {
    if 65 <= c && c <= 90 {
        c - 65
    } else if 97 <= c && c <= 122 {
        c - 71
    } else if 48 <= c && c <= 57 {
        c + 4
    } else if kind != Kind::Small {
        if c == 43 { 62 } else if c == 47 { 63 } else { 64 }
    } else {
        if c == 45 { 62 } else if c == 95 { 63 } else { 64 }
    }
}
SPEC
printf 'pub fn initial() -> u8 { 0 }\n' > "$src/counts.mkt"
awk 'BEGIN {
    print "pub fn initial() -> u8 ensures result == 0;"
    arg="last_observed_number_of_additional_nonnegative_elements"
    for (n=1; n<=48; n++) {
        printf "pub spec fn sum%d(%s: int) -> int { %s",n,arg,arg
        for (i=1; i<24; i++) printf " + %s",arg
        print " }"
    }
}' > "$src/counts.spec.mkt"

pin=$work/pin
wire=$work/wire
bind() {
    "$driver" lock "$pkg" > "$work/lock"
    printf 'makoto-seed/1 sha256:%s\n' "$1" | cmp - "$work/lock"
    printf 'makoto-source-model/56 archive-coverage-v274 sha256:%s sha256:%s sha256:%s 9\n' \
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
coverage() {
    status=0
    digest=$(shasum -a 256 < "$2" | cut -c1-64)
    "$derive" "archive-coverage-v$1" "$2" "$digest" > "$work/current" || status=$?
    test "$status" = 3
    grep '^open ' "$work/current" > "$work/missing"
}
bind 601760e7f5136f77820bc0969b0367f2f85c6c2c3184e38e7e14deaa8d6aeb77 \
    eebbb0bc7cc6a67071aec90637ad9ed2d309a37c764f20bb3675ff1d92b4f08b
printf '%s\n' 'open labels::digit#d.refinement.1' 'open labels::value#s45.postcondition.1' > "$work/expected"
coverage 272 "$work/ordinary"
cmp "$work/expected" "$work/missing"
"$derive" source-model-v56 "$pkg" "$pin" > "$work/report"
grep -q '^total 9 .* local_checks 1 .* local_paths 1 .*open 0$' "$work/report"
"$derive" source-model-candidate-v56 "$pkg" "$work/lock" > "$work/candidate"
cmp "$pin" "$work/candidate"
"$derive" issue-model-selections-v56 "$pkg" "$pin" > "$wire"
test "$(wc -l < "$wire")" -eq 9
awk -F '"' '/"method":115[13]}$/ {print "open", $12}' "$wire" | cmp - "$work/expected"
check=source-model-selections-v56
"$derive" "$check" "$pkg" "$pin" "$wire" > "$work/verified"
sed 's@model/56 archive-coverage-v274@model/55 archive-coverage-v272@' "$pin" > "$work/old"
refuse 1 source-model-selections-v55 "$pkg" "$work/old" "$wire"
for tag in 1151 1153; do
    sed "s/\"method\":$tag}/\"method\":$((tag-1))}/" "$wire" > "$work/changed"
    cmp -s "$wire" "$work/changed" && exit 1
    refuse 1 "$check" "$pkg" "$pin" "$work/changed" --build
done
# Reject foreign references, a colliding prefix, an unrecognised
# declaration, a changed result and a missing definition.
for edit in 's/MakotoPkg.m_labels.T_Kind.v_Small/MakotoPkg.m_labels2.T_Kind.v_Small/' \
    's/def m_labels.sf_digit/def m_labels2.sf_digit/' \
    's/def m_counts.sf_sum1 /opaque m_counts.sf_sum1 /' \
    's/then (62 : Int)/then (61 : Int)/' \
    's/def m_labels.sf_digit/def m_labels.sf_unknown/' \
    's/MakotoPkg.m_labels.sf_digit/MakotoPkg.m_counts.sf_digit/'; do
    sed "$edit" "$work/ordinary" > "$work/altered"
    cmp -s "$work/ordinary" "$work/altered" && exit 1
    coverage 274 "$work/altered"
    grep -Fxq 'open labels::value#s45.postcondition.1' "$work/missing"
done
for action in build build-checked; do
    "$derive" "$check" "$pkg" "$pin" "$wire" "--$action" > "$work/proved.c"
    "$driver" "$action-locked" "$pkg" "$work/lock" > "$work/locked.c"
    cmp "$work/locked.c" "$work/proved.c"
    "${CC:-cc}" -std=c11 -Werror=return-type -Werror=incompatible-pointer-types -DMAKOTO_TEST "$work/proved.c" -o "$work/test"
    "$work/test"
done
sed 's/c == 43 { 62 }/c == 43 { 61 }/' "$src/labels.mkt" > "$work/changed"
cp "$work/changed" "$src/labels.mkt"
refuse 1 "$check" "$pkg" "$pin" "$wire" --build-checked
bind 99ca961e8683c07ff08c28ccbb5b54fa2e88e59db4e000cb431491d5fb90387d \
    35eefd18780e1eed2834ded1de594a23d60c92658b11d6125629841d07dea166
rc=0
"$derive" source-model-v56 "$pkg" "$pin" > "$work/report" || rc=$?
test "$rc" = 3
grep -Fxq 'open labels::value#s45.postcondition.1' "$work/report"
grep -q '^total 9 .* open 1$' "$work/report"
refuse 3 source-model-candidate-v56 "$pkg" "$work/lock"
refuse 1 issue-model-selections-v56 "$pkg" "$pin"
echo 'Verified nine linked statements in both builds. Changed evidence and cross-module edits failed. The wrong digit stayed open.'
