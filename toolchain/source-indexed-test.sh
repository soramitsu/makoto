#!/bin/sh
# Independently exported S0 statements for closed tests with indexed writes to borrowed fields.
set -eu
if [ "$#" != 2 ]; then echo "usage: $0 DERIVE DRIVER" >&2; exit 2; fi
export LC_ALL=C
derive=$1
driver=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-indexed-test.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
pkg=$work/check
mkdir -p "$pkg/src"
cat > "$pkg/Kamotsu.toml" <<'SOURCE'
[package]
name = "check"
version = "0.1.0"
edition = "2027"

[toolchain]
makoto = "0.2.0"
proof_profile = "makoto-linear/4"

[library]
modules = ["check"]

[verification]
memory_safety = "required"
arithmetic_safety = "required"
functional_correctness = "required"
concurrency_safety = "required"
verified_dependencies = true
verified_codegen = false
allow_unproven_assumptions = false
SOURCE
cat > "$pkg/src/check.spec.mkt" <<'SOURCE'
const MASK: [u8; 2] = [5, 3];
#[derive(Copy)]
pub struct State {
    pub words: [u8; 16],
}
#[contract_model("sha256:88a2bd883573ac8ff500fb8831ffd071aacc6e560272ea0c89082471f2d98615")]
pub fn change(words: &mut [u8; 16])
    ensures words.len() == old(words).len();
SOURCE
cat > "$pkg/src/check.mkt" <<'SOURCE'
pub fn change(words: &mut [u8; 16]) {
    words[0] ^= MASK[0];
    words[1] |= MASK[1];
    words[1] &= MASK[0];
}

#[test]
fn updates() {
    let mut state = State { words: [0u8; 16] };
    let prior = state;
    assert state == prior;
    change(&mut state.words);
    let saved = state;
    assert saved == state;
}
SOURCE
pin=$work/pin
wire=$work/receipt
check_archives() {
    "$driver" lock "$pkg" > "$work/lock"
    printf 'makoto-seed/1 sha256:%s\n' "$1" | cmp - "$work/lock"
    printf 'makoto-source-model/62 archive-coverage-v286 sha256:%s sha256:%s sha256:%s 9\n' \
        "$1" "$2" "$3" > "$pin"
    "$derive" export-model-v1 "$pkg" "$pin" --ordinary > "$work/ordinary"
    "$derive" export-model-v1 "$pkg" "$pin" --published > "$work/published"
    test "$(shasum -a 256 < "$work/ordinary" | cut -c1-64)" = "$2"
    test "$(shasum -a 256 < "$work/published" | cut -c1-64)" = "$3"
    ! cmp -s "$work/ordinary" "$work/published" || return 1
}
refuse() {
    status=0
    expected=$1
    shift
    "$derive" "$@" > "$work/refused" 2> "$work/err" || status=$?
    test "$status" = "$expected"
    test ! -s "$work/refused"
}
check_archives b716cd483d3a415180ba9dfee2a7c5ff5089e7b81beda4f1080e4c05a02269e6 \
    2af0dd297b6f8c8034665a14efb3889f65f27e847d134f34b233ca8745c8fb77 \
    d34471bc3df15ed11cc01e4accc12e71c5638db4f9e1845666bddb02e37f1ffe
sed 's@model/62 archive-coverage-v286@model/61 archive-coverage-v284@' "$pin" > "$work/old"
refuse 1 export-model-v1 "$pkg" "$work/old" --published
refuse 1 issue-model-selections-v61 "$pkg" "$work/old"
"$derive" source-model-v62 "$pkg" "$pin" > "$work/report"
grep -q '^total 9 .* open 0$' "$work/report"
grep -Fxq '9 source model obligations verified, including 2 checked weakenings.' "$work/report"
"$derive" source-model-candidate-v62 "$pkg" "$work/lock" > "$work/candidate"
cmp "$pin" "$work/candidate"
"$derive" issue-model-selections-v62 "$pkg" "$pin" > "$wire"
test "$(wc -l < "$wire")" -eq 9
check=source-model-selections-v62
for action in build build-checked; do
    "$derive" "$check" "$pkg" "$pin" "$wire" "--$action" > "$work/proved.c"
    "$driver" "$action-locked" "$pkg" "$work/lock" > "$work/locked.c"
    cmp "$work/locked.c" "$work/proved.c"
    "${CC:-cc}" -std=c11 -Werror=return-type -Werror=incompatible-pointer-types -DMAKOTO_TEST "$work/proved.c" -o "$work/test"
    "$work/test"
done
for edit in '9s/"method":[0-9][0-9]*}/"method":0}/' '9d' '8p'; do
    sed "$edit" "$wire" > "$work/changed"
    ! cmp -s "$wire" "$work/changed" || exit 1
    refuse 1 "$check" "$pkg" "$pin" "$work/changed" --build-checked
done

# Regenerate the lock after each edit. An invalid store or an
# illegal loan must leave the candidate unavailable.
body=$pkg/src/check.mkt
cp "$body" "$work/original"
for edit in 's/let mut state/let state/' 's/change(&mut state.words)/change(\&state.words)/' \
    's/^    words\[0\]/    words[16]/' 's/MASK\[1\]/MASK[2]/' 's/state\.words/state.absent/'; do
    sed "$edit" "$work/original" > "$body"
    ! cmp -s "$body" "$work/original" || exit 1
    refuse 1 "$check" "$pkg" "$pin" "$wire" --build
    "$driver" lock "$pkg" > "$work/changed.lock"
    refuse 1 source-model-candidate-v62 "$pkg" "$work/changed.lock"
done

# The false assertion still produces the independently observed state.
# Publication must never make that assertion provable.
sed 's/saved == state/saved != state/' "$work/original" > "$body"
check_archives 931f86e4138fc827977fd44235060d78ee29f37f14d8d884129c23db8a413194 \
    a5f9b04ae72d30c4b5f675f21c5fca0ab542b46413413ad7248718afbe3b4394 \
    5b74a2fc61e4fe26f325dbbd1ba9dc9176d15c89d181605ee2ebc6a42f4324b3
rc=0
"$derive" source-model-v62 "$pkg" "$pin" > "$work/report" || rc=$?
test "$rc" = 3
grep -Fxq 'open check::updates#s6.assert.1' "$work/report"
grep -q '^total 9 .* open 1$' "$work/report"
refuse 3 source-model-candidate-v62 "$pkg" "$work/lock"
refuse 1 issue-model-selections-v62 "$pkg" "$pin"
refuse 1 "$check" "$pkg" "$pin" "$wire" --build-checked
echo 'Verified indexed test observations and rejected a false state comparison.'
