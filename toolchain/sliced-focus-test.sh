#!/bin/sh
# Recheck a released unprepared sliced payload and every signed matrix
# cell without taking a matrix or an observer as input.
set -eu
seed=${1:?expected bootstrap compiler}
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
fixtures=$here/maintainer/sliced-focus
kernel=$here/../crates/kamotsu/src/native_proof/kernel.mkt
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-sliced-focus.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
export LC_ALL=C

sha() {
    if command -v sha256sum >/dev/null 2>&1; then
        result=$(sha256sum < "$1")
    else
        result=$(shasum -a 256 < "$1")
    fi
    printf '%s' "${result%% *}"
}
statement=$fixtures/statement
cert=$fixtures/certificate
[ "$(sha "$statement")" = 659f50b47babd05df39d8f79aefc8064308291a3367dc955bdb48f98c0bd4269 ]
[ "$(sha "$cert")" = 4d961ec9a04d52f9d13e579ba4a03439e5deab408af0165c3c3c86cbbc172186 ]

# Expose the private entry points in this disposable test module only.
set -- receipts intro focused observed projection selection countdown focus component ranges lower branches binding claim logic reduce statement variant witness bundle digest files
for name do
    cp "$here/tools/$name.mkt" "$work/"
    if [ -f "$here/tools/$name.spec.mkt" ]; then cp "$here/tools/$name.spec.mkt" "$work/"; fi
done
sed 's/^fn receipt_kind(/pub fn receipt_kind(/' "$here/tools/receipts.mkt" > "$work/receipts.mkt"
sed 's/focused_graph/sliced_test_graph/g;s/^fn sliced_test_graph(/pub fn sliced_test_graph(/' "$here/tools/focus.mkt" > "$work/focus.mkt"
[ "$(tail -n 1 "$kernel")" = 'fn main() {}' ]
for module in branches focus; do sed '$d' "$kernel" >> "$work/$module.mkt"; done
for module do printf 'mod %s;\n' "$module"; done > "$work/main.mkt"
cat >> "$work/main.mkt" <<'MKT'
use receipts::receipt_kind;
use component::component_statement;
use focus::sliced_test_graph;
use claim::matches_statement;
use branches::matrices;
use files::argument;
use files::read_file;
use files::bytes_equal;
fn main() -> u8 uses io, fs, alloc, env {
    let mut path: Vec<u8> = vec_new();
    let mut file: Vec<u8> = vec_new();
    let mut mode: Vec<u8> = vec_new();
    let mut s: Vec<u8> = vec_new();
    let mut evidence: Vec<u8> = vec_new();
    if !argument(1, &mut path) || !argument(2, &mut file) || !argument(3, &mut mode) { return 2; }
    if !read_file(&path, &mut s) || !read_file(&file, &mut evidence) { return 2; }
    let base = b"sha256:e14248dfebc6fdfe0ab7a442607e672fdfa86d799d1a6f54e057d4d52b86a43f";
    let goal = b"sha256:a7ad395ca04fa560fa624cb1dd3f1aa8504ddb23dca77e25a53de68f3842232e";
    let id = b"expr::type_expression#s648.postcondition.1";
    // Statement mutations deliberately exercise the inner proof checker.
    if !bytes_equal(&mode, b"inner") && !matches_statement(&s, &goal) { return 2; }
    let mut level: usize = 1;
    if bytes_equal(&mode, b"original") { level = 0; }
    let kind = receipt_kind(&s, &evidence, &base, &goal, &id, level);
    if bytes_equal(&mode, b"matrix") {
        if kind != 9 { return 1; }
        let mut smaller: Vec<u8> = vec_new();
        let mut graph: Vec<u8> = vec_new();
        if !component_statement(&s, &mut smaller) || !sliced_test_graph(&smaller, &mut graph) { return 1; }
        if !matrices(&graph) { return 1; }
    } else { print_uint(kind as u64); }
    0
}
MKT
sh "$here/input.sh" "$work" "$@" > "$work/input"
"$seed" < "$work/input" > "$work/probe.c"
"${CC:-cc}" -std=c11 -O2 -Werror=return-type "$work/probe.c" -o "$work/probe"
probe=$work/probe
"$probe" "$statement" "$cert" matrix > "$work/matrix"
[ "$(wc -l < "$work/matrix")" -eq 1 ]
[ "$(sha "$work/matrix")" = 0406902133db0b91f47e09915fcf555b46e865921fc356980bdb25865a60c1f4 ]
[ "$("$probe" "$statement" "$cert" original)" = 0 ]
[ "$("$probe" "$statement" "$cert" inner)" = 9 ]

# A positive scalar multiple is another valid witness. Changing any
# one coefficient in isolation breaks the contradiction.
head=$(sed 's/\[\[.*$//' "$cert")
weights=$(sed 's/^.*\[\[//;s/\]\]}$//' "$cert")
scaled=$(printf '%s' "$weights" | tr '1' '2')
printf '%s[[%s]]}' "$head" "$scaled" > "$work/changed"
[ "$("$probe" "$statement" "$work/changed" expanded)" = 9 ]
reject() {
    value=$("$probe" "$statement" "$work/changed" expanded)
    if [ "$value" != 0 ]; then echo "Expected strict refusal for $1, received $value" >&2; exit 1; fi
}
i=1
while [ "$i" -le 51 ]; do
    changed=$(printf '%s' "$weights" | awk -v i="$i" -F, 'BEGIN{OFS=","} {$i=$i+1;print}')
    printf '%s[[%s]]}' "$head" "$changed" > "$work/changed"
    reject "coefficient $i"
    i=$((i+1))
done
for value in "1" "0" "${weights%,*}" "$weights,0" "$weights],[$weights" "0$weights" "-$weights" " $weights" "9223372036854775808,$weights"; do
    printf '%s[[%s]]}' "$head" "$value" > "$work/changed"
    reject 'changed matrix shape or malformed weights'
done
for edit in 's/sha256:e1/sha256:01/' 's/sha256:a7/sha256:b7/' 's/s648/s649/' 's/linear\/4/linear\/3/' 's/"profile"/"prepared":false,"profile"/' 's/}$//'; do
    changed=$(sed "$edit" "$cert")
    printf '%s' "$changed" > "$work/changed"
    reject "$edit"
done
{ cat "$cert"; printf '\n'; } > "$work/changed"
reject 'trailing LF'
changed=$(sed 's/"profile"/"prepared":true,"profile"/' "$cert")
printf '%s' "$changed" > "$work/changed"
# A canonical prepared envelope may be decoded. It never receives proof credit.
[ "$("$probe" "$statement" "$work/changed" expanded)" = 1 ]

# Changing an unrelated read preserves the strict scalar contradiction
# but changes the authenticated statement. Exercise both checks.
changed=$(sed 's/Makoto.Seq.get x0_s t279_0/Makoto.Seq.get x0_s x0_first/' "$statement")
printf '%s' "$changed" > "$work/changed"
[ "$("$probe" "$work/changed" "$cert" inner)" = 9 ]
code=0
"$probe" "$work/changed" "$cert" expanded > "$work/out" || code=$?
[ "$code" = 2 ] && [ ! -s "$work/out" ] || exit 1

# These edits are inside the proof grammar. Skip only the outer goal hash
# in the test probe so a broken inner test cannot hide behind that check.
for edit in "\$s/t286_0 = (0/t286_0 = (1/" "\$s/x0_first ≥ x0_limit/x0_first ≤ x0_limit/" \
            's/t2_0 = (Makoto.Seq.len x0_s)/t2_0 = (1 : Int)/' 's/(255 : Int)/(254 : Int)/' \
            's/Makoto.Seq.get x0_s t279_0/Makoto.Seq.get x0_s cr647/' 's/(h112 :/(h113 :/'; do
    changed=$(sed "$edit" "$statement")
    printf '%s' "$changed" > "$work/changed"
    if cmp -s "$work/changed" "$statement"; then echo "No mutation for $edit" >&2; exit 1; fi
    kind=$("$probe" "$work/changed" "$cert" inner)
    if [ "$kind" != 0 ] && [ "$kind" != 1 ]; then echo "Unexpected proof for $edit" >&2; exit 1; fi
done
echo 'makoto-sliced-focus/1 matched 51 rows and 62 columns, checked every multiplier mutation and rejected changed claims.'
