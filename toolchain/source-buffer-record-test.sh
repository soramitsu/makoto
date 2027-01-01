#!/bin/sh
# S0 archives for a record carrying a pending word buffer.
set -eu
if [ "$#" != 2 ]; then echo "usage: $0 DERIVE DRIVER" >&2; exit 2; fi
export LC_ALL=C
derive=$1
driver=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-buffer-record.XXXXXXXX")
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
#[derive(Copy)]
pub struct Batch {
    pub head: [u64; 3],
    pub words: [u64; 2],
    pub count: u64,
}

spec fn collect(input: Seq<u8>, at: int, size: int) -> [u64; 2]
    requires 0 <= at && 0 <= size <= 16 && at + size <= input.len()
    decreases size
{
    if size == 0 {
        [0u64; 2]
    } else {
        let prev = collect(input, at, size - 1);
        let i = size - 1;
        prev.update(i / 8, prev[i / 8] | ((input[at + i] as u64) <<% (((i % 8) * 8) as u32)))
    }
}

spec fn append_bytes(buf: [u64; 2], input: Seq<u8>, start: int, skip: int, size: int) -> [u64; 2]
    requires 0 <= start && 0 <= size && start + size <= input.len()
    requires 0 <= skip && skip + size <= 16
    decreases size
{
    if size == 0 {
        buf
    } else {
        let prev = append_bytes(buf, input, start, skip, size - 1);
        let at = skip + (size - 1);
        let pos = at / 8;
        prev.update(pos, prev[pos] | ((input[start + (size - 1)] as u64) <<% (((at % 8) * 8) as u32)))
    }
}

spec fn after(s: Batch, input: Seq<u8>, start: int, size: int) -> Batch
    requires 0 <= start && 0 <= size && start + size <= input.len()
    requires s.count as int % 16 + size <= 16
{
    let index = s.count as int % 16;
    if size == 0 { s }
    else {
        let data = if index == 0 { collect(input, start, size) }
            else { append_bytes(s.words, input, start, index, size) };
        Batch { head: s.head, words: data, count: s.count +% (size as% u64) }
    }
}

pub fn echo(x: u64) -> u64;
SOURCE
cat > "$pkg/src/factory.mkt" <<'SOURCE'
pub fn echo(x: u64) -> u64 { x }
SOURCE
pin=$work/pin
wire=$work/receipt
check_archives() {
    "$driver" lock "$pkg" > "$work/lock"
    printf 'makoto-seed/1 sha256:%s\n' "$1" | cmp - "$work/lock"
    printf 'makoto-source-model/88 archive-coverage-v338 sha256:%s sha256:%s sha256:%s %s\n' \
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
check_archives 7a68ab69c4faabe57f37936e4af0e24aabb2a2aaca98b5055c224b5f7b3bcf36 \
    c39b84877517514e0c51f8579104b7dd501fc79512c5acf3102e75043f2fc768 30
sed 's@model/88 archive-coverage-v338@model/87 archive-coverage-v336@' "$pin" > "$work/old"
rc=0
"$derive" source-model-v87 "$pkg" "$work/old" > "$work/report" || rc=$?
test "$rc" = 3
grep -Fxq 'open factory::after#d.refinement.1' "$work/report"
grep -q '^total 30 .* open 1$' "$work/report"
refuse 1 issue-model-selections-v87 "$pkg" "$work/old"
refuse 2 source-archive-v88 "$pkg" "$pin"
"$derive" source-model-v88 "$pkg" "$pin" > "$work/report"
grep -q '^total 30 .* buffer_record 1 .*open 0$' "$work/report"
"$derive" source-model-candidate-v88 "$pkg" "$work/lock" > "$work/candidate"
cmp "$pin" "$work/candidate"
"$derive" issue-model-selections-v88 "$pkg" "$pin" > "$wire"
test "$(wc -l < "$wire")" -eq 30
grep -F '"id":"factory::after#d.refinement.1",' "$wire" | grep -Fq '"profile":"makoto-model-selection/88","method":1172}'
check=source-model-selections-v88
for action in build build-checked; do
    "$derive" "$check" "$pkg" "$pin" "$wire" "--$action" > "$work/proved.c"
    "$driver" "$action-locked" "$pkg" "$work/lock" > "$work/locked.c"
    cmp "$work/locked.c" "$work/proved.c"
    "${CC:-cc}" -std=c11 -Werror=return-type -Werror=incompatible-pointer-types -DMAKOTO_TEST "$work/proved.c" -o "$work/test"
    "$work/test"
done
for edit in 's/"method":1172}/"method":1171}/' 's/"method":1172}/"method":972}/' 's/"method":1172}/"method":1173}/' '1d' '1p'; do
    sed "$edit" "$wire" > "$work/changed"
    ! cmp -s "$wire" "$work/changed" || exit 1
    refuse 1 "$check" "$pkg" "$pin" "$work/changed" --build-checked
done

# No earlier model may replay method 1172.
version=0
for coverage in 153 154 166 168 170 172 174 176 178 182 184 186 188 190 192 194 196 198 200 202 204 206 208 210 212 214 216 218 220 222 224 226 228 230 232 234 236 238 240 242 244 246 248 250 252 254 256 258 260 262 264 266 268 270 272 274 276 278 280 282 284 286 288 290 292 294 296 298 300 302 304 306 308 310 312 314 316 318 320 322 324 326 328 330 332 334 336; do
    version=$((version + 1))
    sed "s@model/88 archive-coverage-v338@model/$version archive-coverage-v$coverage@" "$pin" > "$work/old"
    sed "s@model-selection/88@model-selection/$version@g" "$wire" > "$work/changed"
    refuse 1 "source-model-selections-v$version" "$pkg" "$work/old" "$work/changed" --build
done
test "$version" = 87

body=$pkg/src/factory.spec.mkt
cp "$body" "$work/original"
sed 's/start, index, size)/start, index, size + 1)/' "$work/original" > "$body"
refuse 1 "$check" "$pkg" "$pin" "$wire" --build
check_archives 3e7f259ee62f797016b076e2fe2ca658a4f619adf9953ed42fb59593ee54f30a \
    2d7553cc90cb0de68c556951b033c1d6d737f52975e97a02a8a8e5a4da52b3a5 30
rc=0
"$derive" source-model-v88 "$pkg" "$pin" > "$work/report" || rc=$?
test "$rc" = 3
grep -Fxq 'open factory::after#d.spec_wf.4' "$work/report"
grep -Fxq 'open factory::after#d.spec_wf.5' "$work/report"
grep -Fxq 'open factory::after#d.refinement.1' "$work/report"
grep -q '^total 30 .* buffer_record 0 .*open 3$' "$work/report"
refuse 3 source-model-candidate-v88 "$pkg" "$work/lock"
refuse 1 issue-model-selections-v88 "$pkg" "$pin"
refuse 1 "$check" "$pkg" "$pin" "$wire" --build-checked
echo 'Verified the pending word buffer and rejected an append exceeding the available range.'
