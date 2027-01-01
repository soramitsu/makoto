#!/bin/sh
# S0 archives for a conditional element of a fixed list.
set -eu
if [ "$#" != 2 ]; then echo "usage: $0 DERIVE DRIVER" >&2; exit 2; fi
export LC_ALL=C
derive=$1
driver=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-conditional-list.XXXXXXXX")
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
const PAIR: [u64; 2] = [12, 34];

spec fn tagged(data: [u64; 2], tag: u64, last: bool) -> [u64; 4] {
    [data[0], data[1], PAIR[0] ^ tag, if last { !PAIR[1] } else { PAIR[1] }]
}

pub fn make(data: [u64; 2], tag: u64, last: bool) -> [u64; 4]
    ensures result == tagged(data, tag, last);
SOURCE
cat > "$pkg/src/factory.mkt" <<'SOURCE'
pub fn make(data: [u64; 2], tag: u64, last: bool) -> [u64; 4] {
    [data[0], data[1], PAIR[0] ^ tag, if last { !PAIR[1] } else { PAIR[1] }]
}
SOURCE
pin=$work/pin
wire=$work/receipt
check_archives() {
    "$driver" lock "$pkg" > "$work/lock"
    printf 'makoto-seed/1 sha256:%s\n' "$1" | cmp - "$work/lock"
    printf 'makoto-source-model/81 archive-coverage-v324 sha256:%s sha256:%s sha256:%s %s\n' \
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
check_archives cc4a74b844ceb7cb12c9c30c1194b1ce13ccd7be922ab2abbc34e8019819caf0 \
    aa23ff46769825263b456df52ab53501850994b5096f06a57edbb853fd765cb9 12
sed 's@model/81 archive-coverage-v324@model/80 archive-coverage-v322@' "$pin" > "$work/old"
rc=0
"$derive" source-model-v80 "$pkg" "$work/old" > "$work/report" || rc=$?
test "$rc" = 3
grep -Fxq 'open factory::make#s17.postcondition.1' "$work/report"
grep -q '^total 12 .* open 1$' "$work/report"
refuse 1 issue-model-selections-v80 "$pkg" "$work/old"
refuse 2 source-archive-v81 "$pkg" "$pin"
"$derive" source-model-v81 "$pkg" "$pin" > "$work/report"
grep -q '^total 12 .* conditional_list 1 .*open 0$' "$work/report"
"$derive" source-model-candidate-v81 "$pkg" "$work/lock" > "$work/candidate"
cmp "$pin" "$work/candidate"
"$derive" issue-model-selections-v81 "$pkg" "$pin" > "$wire"
test "$(wc -l < "$wire")" -eq 12
grep -F '"id":"factory::make#s17.postcondition.1",' "$wire" | grep -Fq '"profile":"makoto-model-selection/81","method":1205}'
check=source-model-selections-v81
for action in build build-checked; do
    "$derive" "$check" "$pkg" "$pin" "$wire" "--$action" > "$work/proved.c"
    "$driver" "$action-locked" "$pkg" "$work/lock" > "$work/locked.c"
    cmp "$work/locked.c" "$work/proved.c"
    "${CC:-cc}" -std=c11 -Werror=return-type -Werror=incompatible-pointer-types -DMAKOTO_TEST "$work/proved.c" -o "$work/test"
    "$work/test"
done
for edit in 's/"method":1205}/"method":1204}/' 's/"method":1205}/"method":1005}/' 's/"method":1205}/"method":1206}/' '1d' '1p'; do
    sed "$edit" "$wire" > "$work/changed"
    ! cmp -s "$wire" "$work/changed" || exit 1
    refuse 1 "$check" "$pkg" "$pin" "$work/changed" --build-checked
done

# No earlier model may replay method 1205.
version=0
for coverage in 153 154 166 168 170 172 174 176 178 182 184 186 188 190 192 194 196 198 200 202 204 206 208 210 212 214 216 218 220 222 224 226 228 230 232 234 236 238 240 242 244 246 248 250 252 254 256 258 260 262 264 266 268 270 272 274 276 278 280 282 284 286 288 290 292 294 296 298 300 302 304 306 308 310 312 314 316 318 320 322; do
    version=$((version + 1))
    sed "s@model/81 archive-coverage-v324@model/$version archive-coverage-v$coverage@" "$pin" > "$work/old"
    sed "s@model-selection/81@model-selection/$version@g" "$wire" > "$work/changed"
    refuse 1 "source-model-selections-v$version" "$pkg" "$work/old" "$work/changed" --build
done
test "$version" = 80

body=$pkg/src/factory.mkt
cp "$body" "$work/original"
sed 's/else { PAIR\[1\]/else { PAIR[0]/' "$work/original" > "$body"
refuse 1 "$check" "$pkg" "$pin" "$wire" --build
check_archives 4b5053e3897d96353c9da2b3d0057c3bda5cb712ac5fb0a93839d1440df32fb2 \
    70e5e7a1fe3e7244b6603832f1e89140794443fff55719acff6db3cdfd1abb98 12
rc=0
"$derive" source-model-v81 "$pkg" "$pin" > "$work/report" || rc=$?
test "$rc" = 3
grep -Fxq 'open factory::make#s17.postcondition.1' "$work/report"
grep -q '^total 12 .* conditional_list 0 .*open 1$' "$work/report"
refuse 3 source-model-candidate-v81 "$pkg" "$work/lock"
refuse 1 issue-model-selections-v81 "$pkg" "$pin"
refuse 1 "$check" "$pkg" "$pin" "$wire" --build-checked
echo 'Verified a conditional list element and rejected a changed false branch.'
