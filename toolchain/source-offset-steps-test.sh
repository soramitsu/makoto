#!/bin/sh
# S0 archives for a loop writing at an independent byte offset.
set -eu
if [ "$#" != 2 ]; then echo "usage: $0 DERIVE DRIVER" >&2; exit 2; fi
export LC_ALL=C
derive=$1
driver=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-offset-steps.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
pkg=$work/factory
mkdir -p "$pkg/src"
cat > "$pkg/Kamotsu.toml" <<'SOURCE'
[package]
name = "factory"
version = "0.1.0"
edition = "2027"

[toolchain]
makoto = "0.2.0"
proof_profile = "makoto-linear/4"

[library]
modules = ["factory"]

[verification]
memory_safety = "required"
arithmetic_safety = "required"
functional_correctness = "required"
concurrency_safety = "required"
verified_dependencies = true
verified_codegen = false
allow_unproven_assumptions = false
SOURCE
cat > "$pkg/src/factory.spec.mkt" <<'SOURCE'
spec fn append_bytes(buf: [u32; 3], input: Seq<u8>, start: int, skip: int, size: int) -> [u32; 3]
    requires 0 <= start && 0 <= size && start + size <= input.len()
    requires 0 <= skip && skip + size <= 12
    decreases size
{
    if size == 0 {
        buf
    } else {
        let prev = append_bytes(buf, input, start, skip, size - 1);
        let at = skip + (size - 1);
        let pos = at / 4;
        prev.update(pos, prev[pos] | ((input[start + (size - 1)] as u32) <<% (((at % 4) * 8) as u32)))
    }
}

pub fn echo(x: u64) -> u64;
SOURCE
cat > "$pkg/src/factory.mkt" <<'SOURCE'
fn append(buf: &mut [u32; 3], input: &[u8], start: usize, skip: usize, size: usize)
    requires start <= input.len() && size <= input.len() - start
    requires skip <= 12 && size <= 12 - skip
    ensures buf == append_bytes(old(buf), input, start as int, skip as int, size as int)
{
    let mut written: usize = 0;
    while written < size
        invariant written <= size
        invariant buf == append_bytes(old(buf), input, start as int, skip as int, written as int)
        decreases size - written
    {
        let at = skip + written;
        buf[at / 4] |= (input[start + written] as u32) <<% ((at % 4) as u32 * 8);
        written += 1;
    }
}

pub fn echo(x: u64) -> u64 { x }
SOURCE
pin=$work/pin
wire=$work/receipt
check_archives() {
    "$driver" lock "$pkg" > "$work/lock"
    printf 'makoto-seed/1 sha256:%s\n' "$1" | cmp - "$work/lock"
    printf 'makoto-source-model/80 archive-coverage-v322 sha256:%s sha256:%s sha256:%s %s\n' \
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
check_archives b6c2907c67d34a5bdf1a579feabcf604ec4a9708e65e11c6b9956ebaab70c3db \
    6b114a23696ee17bb8cedc953443745eed517e9161d46ee962b542ff5a2623aa 37
sed 's@model/80 archive-coverage-v322@model/79 archive-coverage-v320@' "$pin" > "$work/old"
rc=0
"$derive" source-model-v79 "$pkg" "$work/old" > "$work/report" || rc=$?
test "$rc" = 3
grep -Fxq 'open factory::append#s1.invariant_preserved.2' "$work/report"
grep -q '^total 37 .* open 1$' "$work/report"
refuse 1 issue-model-selections-v79 "$pkg" "$work/old"
refuse 2 source-archive-v80 "$pkg" "$pin"
"$derive" source-model-v80 "$pkg" "$pin" > "$work/report"
grep -q '^total 37 .* offset_steps 1 .*open 0$' "$work/report"
"$derive" source-model-candidate-v80 "$pkg" "$work/lock" > "$work/candidate"
cmp "$pin" "$work/candidate"
"$derive" issue-model-selections-v80 "$pkg" "$pin" > "$wire"
test "$(wc -l < "$wire")" -eq 37
grep -F '"id":"factory::append#s1.invariant_preserved.2",' "$wire" | grep -Fq '"profile":"makoto-model-selection/80","method":1204}'
check=source-model-selections-v80
for action in build build-checked; do
    "$derive" "$check" "$pkg" "$pin" "$wire" "--$action" > "$work/proved.c"
    "$driver" "$action-locked" "$pkg" "$work/lock" > "$work/locked.c"
    cmp "$work/locked.c" "$work/proved.c"
    "${CC:-cc}" -std=c11 -Werror=return-type -Werror=incompatible-pointer-types -DMAKOTO_TEST "$work/proved.c" -o "$work/test"
    "$work/test"
done
for edit in 's/"method":1204}/"method":1203}/' 's/"method":1204}/"method":1004}/' 's/"method":1204}/"method":1205}/' '1d' '1p'; do
    sed "$edit" "$wire" > "$work/changed"
    ! cmp -s "$wire" "$work/changed" || exit 1
    refuse 1 "$check" "$pkg" "$pin" "$work/changed" --build-checked
done

# No earlier model may replay method 1204.
version=0
for coverage in 153 154 166 168 170 172 174 176 178 182 184 186 188 190 192 194 196 198 200 202 204 206 208 210 212 214 216 218 220 222 224 226 228 230 232 234 236 238 240 242 244 246 248 250 252 254 256 258 260 262 264 266 268 270 272 274 276 278 280 282 284 286 288 290 292 294 296 298 300 302 304 306 308 310 312 314 316 318 320; do
    version=$((version + 1))
    sed "s@model/80 archive-coverage-v322@model/$version archive-coverage-v$coverage@" "$pin" > "$work/old"
    sed "s@model-selection/80@model-selection/$version@g" "$wire" > "$work/changed"
    refuse 1 "source-model-selections-v$version" "$pkg" "$work/old" "$work/changed" --build
done
test "$version" = 79

body=$pkg/src/factory.mkt
cp "$body" "$work/original"
sed 's/as u32 \* 8/as u32 * 7/' "$work/original" > "$body"
refuse 1 "$check" "$pkg" "$pin" "$wire" --build
check_archives 199c3a3dcd04752df0ca034788baea4acc555ce0a2cdbe40e0c754e52680971a \
    af2684b07544285c6abc969f5a7d9f07362c8a734b9dec8900204b5575430e7c 37
rc=0
"$derive" source-model-v80 "$pkg" "$pin" > "$work/report" || rc=$?
test "$rc" = 3
grep -Fxq 'open factory::append#s1.invariant_preserved.2' "$work/report"
grep -q '^total 37 .* offset_steps 0 .*open 1$' "$work/report"
refuse 3 source-model-candidate-v80 "$pkg" "$work/lock"
refuse 1 issue-model-selections-v80 "$pkg" "$pin"
refuse 1 "$check" "$pkg" "$pin" "$wire" --build-checked
echo 'Verified an array loop with independent offsets and rejected an incorrect byte shift.'
