#!/bin/sh
# S0 archives for loop preservation of guarded array equations.
set -eu
if [ "$#" != 2 ]; then echo "usage: $0 DERIVE DRIVER" >&2; exit 2; fi
export LC_ALL=C
derive=$1
driver=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-counted-steps.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
pkg=$work/steps
mkdir -p "$pkg/src"
cat > "$pkg/Kamotsu.toml" <<'SOURCE'
[package]
name = "steps"
version = "0.1.0"
edition = "2027"

[toolchain]
makoto = "0.2.0"
proof_profile = "makoto-linear/4"

[library]
modules = ["steps"]

[verification]
memory_safety = "required"
arithmetic_safety = "required"
functional_correctness = "required"
concurrency_safety = "required"
verified_dependencies = true
verified_codegen = false
allow_unproven_assumptions = false
SOURCE
cat > "$pkg/src/steps.spec.mkt" <<'SOURCE'
spec fn bytes(input: [u32; 2], k: int) -> [u8; 8]
    requires 0 <= k <= 8
    decreases k
{
    if k == 0 {
        [0u8; 8]
    } else {
        let slot = k - 1;
        let next = (input[slot / 4] >> (((slot % 4) * 8) as u32)) as% u8;
        bytes(input, k - 1).update(slot, next)
    }
}

spec fn words(input: Seq<u8>, start: int, k: int) -> [u64; 2]
    requires 0 <= start && 0 <= k <= 16 && start + k <= input.len()
    decreases k
{
    if k == 0 {
        [0u64; 2]
    } else {
        let data = words(input, start, k - 1);
        let slot = k - 1;
        data.update(slot / 8, data[slot / 8] | ((input[start + slot] as u64) <<% (((slot % 8) * 8) as u32)))
    }
}

pub fn echo(x: u64) -> u64
    ensures result == x;
SOURCE
cat > "$pkg/src/steps.mkt" <<'SOURCE'
fn spread(input: &[u32; 2]) -> [u8; 8]
    ensures result == bytes(input, 8)
{
    let mut out = [0u8; 8];
    let mut pos: usize = 0;
    while pos < 8
        invariant pos <= 8
        invariant out == bytes(input, pos as int)
        decreases 8 - pos
    {
        out[pos] = (input[pos / 4] >> (((pos % 4) * 8) as u32)) as% u8;
        pos += 1;
    }
    out
}

fn gather(input: &[u8], start: usize, size: usize) -> [u64; 2]
    requires start <= input.len() && size <= 16 && size <= input.len() - start
    ensures result == words(input, start as int, size as int)
{
    let mut result_words = [0u64; 2];
    let mut pos: usize = 0;
    while pos < size
        invariant pos <= size
        invariant result_words == words(input, start as int, pos as int)
        decreases size - pos
    {
        result_words[pos / 8] |= (input[start + pos] as u64) <<% (((pos % 8) * 8) as u32);
        pos += 1;
    }
    result_words
}

pub fn echo(x: u64) -> u64 {
    x
}
SOURCE
pin=$work/pin
wire=$work/receipt
check_archives() {
    "$driver" lock "$pkg" > "$work/lock"
    printf 'makoto-seed/1 sha256:%s\n' "$1" | cmp - "$work/lock"
    printf 'makoto-source-model/67 archive-coverage-v296 sha256:%s sha256:%s sha256:%s %s\n' \
        "$1" "$2" "$2" "$3" > "$pin"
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
check_archives bb1f722c57adf3a633c795d1331748e8066cb787ab1dc927bbacc352e20a694e \
    415cbb957be9b39520c9ed29ce60ac4b8c2e3c4d1d78fe6b8d8f07240ca7dcb8 60
sed 's@model/67 archive-coverage-v296@model/66 archive-coverage-v294@' "$pin" > "$work/old"
rc=0
"$derive" source-model-v66 "$pkg" "$work/old" > "$work/report" || rc=$?
test "$rc" = 3
for item in spread gather; do
    grep -Fxq "open steps::$item#s2.invariant_preserved.2" "$work/report"
done
grep -q '^total 60 .* counted_arrays 2 .*open 2$' "$work/report"
refuse 1 issue-model-selections-v66 "$pkg" "$work/old"
"$derive" source-model-v67 "$pkg" "$pin" > "$work/report"
grep -q '^total 60 .* counted_arrays 2 .*counted_steps 2 .*open 0$' "$work/report"
"$derive" source-model-candidate-v67 "$pkg" "$work/lock" > "$work/candidate"
cmp "$pin" "$work/candidate"
"$derive" issue-model-selections-v67 "$pkg" "$pin" > "$wire"
test "$(wc -l < "$wire")" -eq 60
for item in spread gather; do
    grep -F '"id":"steps::'"$item"'#s2.invariant_preserved.2",' "$wire" | grep -Fq '"profile":"makoto-model-selection/67","method":1223}'
done
check=source-model-selections-v67
for action in build build-checked; do
    "$derive" "$check" "$pkg" "$pin" "$wire" "--$action" > "$work/proved.c"
    "$driver" "$action-locked" "$pkg" "$work/lock" > "$work/locked.c"
    cmp "$work/locked.c" "$work/proved.c"
    "${CC:-cc}" -std=c11 -Werror=return-type -Werror=incompatible-pointer-types -DMAKOTO_TEST "$work/proved.c" -o "$work/test"
    "$work/test"
done
for edit in 's/"method":1223}/"method":1222}/' 's/"method":1223}/"method":1023}/' 's/"method":1223}/"method":1224}/' '1d' '1p'; do
    sed "$edit" "$wire" > "$work/changed"
    ! cmp -s "$wire" "$work/changed" || exit 1
    refuse 1 "$check" "$pkg" "$pin" "$work/changed" --build-checked
done
refuse 1 source-model-selections-v66 "$pkg" "$work/old" "$wire" --build

# Moving by six bits gives a different element at the second iteration.
source=$pkg/src/steps.mkt
cp "$source" "$work/original"
sed 's/(pos % 4) \* 8/(pos % 4) * 6/' "$work/original" > "$source"
refuse 1 "$check" "$pkg" "$pin" "$wire" --build
check_archives c02d0c5962f52b749dc0ed868ecdd17d8618cb9d93ba605336a397a4b40a6bc8 \
    d3ae6926f2c0a955c88b5b114cdce0c22cd117120252f0f0d064a784a77f875e 60
rc=0
"$derive" source-model-v67 "$pkg" "$pin" > "$work/report" || rc=$?
test "$rc" = 3
grep -Fxq 'open steps::spread#s2.invariant_preserved.2' "$work/report"
grep -q '^total 60 .* counted_steps 1 .*open 1$' "$work/report"
refuse 3 source-model-candidate-v67 "$pkg" "$work/lock"
refuse 1 issue-model-selections-v67 "$pkg" "$pin"
refuse 1 "$check" "$pkg" "$pin" "$wire" --build-checked
echo 'Verified both recursive array loop steps and rejected a changed shift.'
