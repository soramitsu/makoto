#!/bin/sh
# S0 archives for a returned record after a partial write.
set -eu
if [ "$#" != 2 ]; then echo "usage: $0 DERIVE DRIVER" >&2; exit 2; fi
export LC_ALL=C
derive=$1
driver=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-buffer-result.XXXXXXXX")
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
fn append(buf: &mut [u64; 2], input: &[u8], start: usize, skip: usize, size: usize)
    requires start <= input.len() && size <= input.len() - start
    requires skip <= 16 && size <= 16 - skip
    ensures buf == append_bytes(old(buf), input, start as int, skip as int, size as int)
{
    let mut written: usize = 0;
    while written < size
        invariant written <= size
        invariant buf == append_bytes(old(buf), input, start as int, skip as int, written as int)
        decreases size - written
    {
        let at = skip + written;
        buf[at / 8] |= (input[start + written] as u64) <<% ((at % 8) as u32 * 8);
        written += 1;
    }
}

fn load(input: &[u8], at: usize, size: usize) -> [u64; 2]
    requires at <= input.len() && size <= 16 && size <= input.len() - at
    ensures result == collect(input, at as int, size as int)
{
    let mut words = [0u64; 2];
    let mut i: usize = 0;
    while i < size
        invariant i <= size
        invariant words == collect(input, at as int, i as int)
        decreases size - i
    {
        words[i / 8] |= (input[at + i] as u64) <<% (((i % 8) * 8) as u32);
        i += 1;
    }
    words
}

fn insert(s: &mut Batch, input: &[u8], start: usize, size: usize)
    requires start <= input.len() && size <= input.len() - start
    requires size as int + s.count as int % 16 <= 16
    requires size as int + s.count as int <= u64::MAX
    ensures s == after(old(s), input, start as int, size as int)
{
    if size == 0 { return; }
    let skip = (s.count % 16) as usize;
    if skip == 0 {
        s.words = load(&input, start, size);
        s.count += size as u64;
        return;
    } else {
        append(&mut s.words, &input, start, skip, size);
    }
    s.count += size as u64;
}

pub fn echo(x: u64) -> u64 { x }
SOURCE
pin=$work/pin
wire=$work/receipt
check_archives() {
    "$driver" lock "$pkg" > "$work/lock"
    printf 'makoto-seed/1 sha256:%s\n' "$1" | cmp - "$work/lock"
    printf 'makoto-source-model/89 archive-coverage-v340 sha256:%s sha256:%s sha256:%s %s\n' \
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
check_archives f1ec2e12fbe8ba38a07645d109ab437a9eb96cd2064ab1b47af83956b8c3fd4c \
    fe2cbad769c4498872408bdd7d210f87a7cf299c090238ada76f2a43cb60caf2 90
sed 's@model/89 archive-coverage-v340@model/88 archive-coverage-v338@' "$pin" > "$work/old"
rc=0
"$derive" source-model-v88 "$pkg" "$work/old" > "$work/report" || rc=$?
test "$rc" = 3
grep -Fxq 'open factory::insert#s14.postcondition.1' "$work/report"
grep -Fxq 'open factory::insert#s20.postcondition.1' "$work/report"
grep -q '^total 90 .* open 2$' "$work/report"
refuse 1 issue-model-selections-v88 "$pkg" "$work/old"
refuse 2 source-archive-v89 "$pkg" "$pin"
"$derive" source-model-v89 "$pkg" "$pin" > "$work/report"
grep -q '^total 90 .* buffer_record 1 .*buffer_result 2 .*open 0$' "$work/report"
"$derive" source-model-candidate-v89 "$pkg" "$work/lock" > "$work/candidate"
cmp "$pin" "$work/candidate"
"$derive" issue-model-selections-v89 "$pkg" "$pin" > "$wire"
test "$(wc -l < "$wire")" -eq 90
grep -F '"id":"factory::insert#s14.postcondition.1",' "$wire" | grep -Fq '"profile":"makoto-model-selection/89","method":1173}'
grep -F '"id":"factory::insert#s20.postcondition.1",' "$wire" | grep -Fq '"profile":"makoto-model-selection/89","method":1173}'
check=source-model-selections-v89
for action in build build-checked; do
    "$derive" "$check" "$pkg" "$pin" "$wire" "--$action" > "$work/proved.c"
    "$driver" "$action-locked" "$pkg" "$work/lock" > "$work/locked.c"
    cmp "$work/locked.c" "$work/proved.c"
    "${CC:-cc}" -std=c11 -Werror=return-type -Werror=incompatible-pointer-types -DMAKOTO_TEST "$work/proved.c" -o "$work/test"
    "$work/test"
done
for edit in 's/"method":1173}/"method":1172}/' 's/"method":1173}/"method":973}/' 's/"method":1173}/"method":1174}/' '1d' '1p'; do
    sed "$edit" "$wire" > "$work/changed"
    ! cmp -s "$wire" "$work/changed" || exit 1
    refuse 1 "$check" "$pkg" "$pin" "$work/changed" --build-checked
done

# No earlier model may replay method 1173.
version=0
for coverage in 153 154 166 168 170 172 174 176 178 182 184 186 188 190 192 194 196 198 200 202 204 206 208 210 212 214 216 218 220 222 224 226 228 230 232 234 236 238 240 242 244 246 248 250 252 254 256 258 260 262 264 266 268 270 272 274 276 278 280 282 284 286 288 290 292 294 296 298 300 302 304 306 308 310 312 314 316 318 320 322 324 326 328 330 332 334 336 338; do
    version=$((version + 1))
    sed "s@model/89 archive-coverage-v340@model/$version archive-coverage-v$coverage@" "$pin" > "$work/old"
    sed "s@model-selection/89@model-selection/$version@g" "$wire" > "$work/changed"
    refuse 1 "source-model-selections-v$version" "$pkg" "$work/old" "$work/changed" --build
done
test "$version" = 88

body=$pkg/src/factory.mkt
cp "$body" "$work/original"
sed 's/^        s.count += size as u64;/        s.count += 0;/' "$work/original" > "$body"
refuse 1 "$check" "$pkg" "$pin" "$wire" --build
check_archives 2a62ae52e85437ebbe95ab580e3ca7db0bb779ecc5b928c276604db6cb78ec16 \
    3b18cc7497c24debec50063976fc7b0b160d84610c0b2a8754a0de29509cd15d 89
rc=0
"$derive" source-model-v89 "$pkg" "$pin" > "$work/report" || rc=$?
test "$rc" = 3
grep -Fxq 'open factory::insert#s13.postcondition.1' "$work/report"
grep -q '^total 89 .* buffer_record 1 .*buffer_result 1 .*open 1$' "$work/report"
refuse 3 source-model-candidate-v89 "$pkg" "$work/lock"
refuse 1 issue-model-selections-v89 "$pkg" "$pin"
refuse 1 "$check" "$pkg" "$pin" "$wire" --build-checked
echo 'Verified both pending-buffer return paths and rejected an incorrect count on the empty path.'
