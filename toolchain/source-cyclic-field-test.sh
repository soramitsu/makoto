#!/bin/sh
# S0 archives for cyclic indices into conditionally replaced array fields.
set -eu
if [ "$#" != 2 ]; then echo "usage: $0 DERIVE DRIVER" >&2; exit 2; fi
export LC_ALL=C
derive=$1
driver=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-cyclic-field.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
pkg=$work/slots
mkdir -p "$pkg/src"
cat > "$pkg/Kamotsu.toml" <<'SOURCE'
[package]
name = "slots"
version = "0.1.0"
edition = "2027"

[toolchain]
makoto = "0.2.0"
proof_profile = "makoto-linear/4"

[library]
modules = ["slots"]

[verification]
memory_safety = "required"
arithmetic_safety = "required"
functional_correctness = "required"
concurrency_safety = "required"
verified_dependencies = true
verified_codegen = false
allow_unproven_assumptions = false
SOURCE
cat > "$pkg/src/slots.spec.mkt" <<'SOURCE'
#[derive(Copy)]
pub struct Block {
    pub words: [u64; 3],
    pub used: usize,
}

spec fn pick(block: Block) -> int {
    let at = block.used as int % 6;
    let reset = at == 0 && block.used != 0;
    let data = if reset { [0u64; 3] } else { block.words };
    data[at / 2] as int
}

pub fn fetch(block: &mut Block) -> u64;
SOURCE
cat > "$pkg/src/slots.mkt" <<'SOURCE'
pub fn fetch(block: &mut Block) -> u64 {
    let at = block.used % 6;
    if at == 0 && block.used != 0 {
        block.words = [0u64; 3];
    }
    block.words[at / 2]
}
SOURCE
pin=$work/pin
wire=$work/receipt
check_archives() {
    "$driver" lock "$pkg" > "$work/lock"
    printf 'makoto-seed/1 sha256:%s\n' "$1" | cmp - "$work/lock"
    printf 'makoto-source-model/70 archive-coverage-v302 sha256:%s sha256:%s sha256:%s %s\n' \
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
check_archives 499f9daeee365538f43536ce0d1962e3e5a0291111550069e5c4580657c23026 \
    37f3413807b5ef554e8aca4f07712003dc1c8dfaef13a377dece7e307a44c641 6
sed 's@model/70 archive-coverage-v302@model/69 archive-coverage-v300@' "$pin" > "$work/old"
rc=0
"$derive" source-model-v69 "$pkg" "$work/old" > "$work/report" || rc=$?
test "$rc" = 3
for id in pick#d.spec_wf.3 fetch#s12.bounds.1; do
    grep -Fxq "open slots::$id" "$work/report"
done
grep -q '^total 6 .* open 2$' "$work/report"
refuse 1 issue-model-selections-v69 "$pkg" "$work/old"
"$derive" source-model-v70 "$pkg" "$pin" > "$work/report"
grep -q '^total 6 .* cyclic_field 2 .*open 0$' "$work/report"
"$derive" source-model-candidate-v70 "$pkg" "$work/lock" > "$work/candidate"
cmp "$pin" "$work/candidate"
"$derive" issue-model-selections-v70 "$pkg" "$pin" > "$wire"
test "$(wc -l < "$wire")" -eq 6
for id in pick#d.spec_wf.3 fetch#s12.bounds.1; do
    grep -F '"id":"slots::'"$id"'",' "$wire" | grep -Fq '"profile":"makoto-model-selection/70","method":1213}'
done
check=source-model-selections-v70
for action in build build-checked; do
    "$derive" "$check" "$pkg" "$pin" "$wire" "--$action" > "$work/proved.c"
    "$driver" "$action-locked" "$pkg" "$work/lock" > "$work/locked.c"
    cmp "$work/locked.c" "$work/proved.c"
    "${CC:-cc}" -std=c11 -Werror=return-type -Werror=incompatible-pointer-types -DMAKOTO_TEST "$work/proved.c" -o "$work/test"
    "$work/test"
done
for edit in 's/"method":1213}/"method":1212}/' 's/"method":1213}/"method":1013}/' 's/"method":1213}/"method":1214}/' '3d' '3p'; do
    sed "$edit" "$wire" > "$work/changed"
    ! cmp -s "$wire" "$work/changed" || exit 1
    refuse 1 "$check" "$pkg" "$pin" "$work/changed" --build-checked
done

# No earlier profile may use method 1213.
version=0
for coverage in 153 154 166 168 170 172 174 176 178 182 184 186 188 190 192 194 196 198 200 202 204 206 208 210 212 214 216 218 220 222 224 226 228 230 232 234 236 238 240 242 244 246 248 250 252 254 256 258 260 262 264 266 268 270 272 274 276 278 280 282 284 286 288 290 292 294 296 298 300; do
    version=$((version + 1))
    sed "s@model/70 archive-coverage-v302@model/$version archive-coverage-v$coverage@" "$pin" > "$work/old"
    sed "s@model-selection/70@model-selection/$version@g" "$wire" > "$work/changed"
    refuse 1 "source-model-selections-v$version" "$pkg" "$work/old" "$work/changed" --build
done
test "$version" = 69

# With used = 6 the changed remainder now selects index 3 in both forms.
for file in slots.mkt slots.spec.mkt; do
    cp "$pkg/src/$file" "$work/original"
    sed 's/used % 6/used % 7/;s/int % 6/int % 7/' "$work/original" > "$pkg/src/$file"
done
refuse 1 "$check" "$pkg" "$pin" "$wire" --build
check_archives 05c340e60a9975db7beb9560f0ebe64b3bd82715cde4f8a31666ff4aec250c68 \
    761d3a1ba5ca88969c25b9137380407d091d467814e19d0b9b0e402d690268d4 6
rc=0
"$derive" source-model-v70 "$pkg" "$pin" > "$work/report" || rc=$?
test "$rc" = 3
for id in pick#d.spec_wf.3 fetch#s12.bounds.1; do
    grep -Fxq "open slots::$id" "$work/report"
done
grep -q '^total 6 .* cyclic_field 0 .*open 2$' "$work/report"
refuse 3 source-model-candidate-v70 "$pkg" "$work/lock"
refuse 1 issue-model-selections-v70 "$pkg" "$pin"
refuse 1 "$check" "$pkg" "$pin" "$wire" --build-checked
echo 'Verified both cyclic field bounds and rejected a remainder exceeding capacity.'
