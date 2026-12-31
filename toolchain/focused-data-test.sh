#!/bin/sh
# Recheck a released unprepared focused proof and every signed matrix
# cell without taking a matrix or an observer as input.
set -eu
seed=${1:?expected bootstrap compiler}
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
fixtures=$here/maintainer/focused-data
kernel=$here/../crates/kamotsu/src/native_proof/kernel.mkt
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-focused-data.XXXXXXXX")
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
[ "$(sha "$statement")" = 90da5e48959411d4b31d201b8d187add114bf85ffd7267e1b25fa5deeed3d96b ]
[ "$(sha "$cert")" = 3096bf02e19b2490975101392493ccc451fad5159211cc93152376d9ae8bfa08 ]

# Expose the private entry points in this disposable test module only.
set -- receipts intro focused observed projection selection countdown focus component ranges lower branches binding claim logic reduce statement variant witness bundle digest files
for name do
    cp "$here/tools/$name.mkt" "$work/"
    if [ -f "$here/tools/$name.spec.mkt" ]; then cp "$here/tools/$name.spec.mkt" "$work/"; fi
done
sed 's/^fn receipt_kind(/pub fn receipt_kind(/' "$here/tools/receipts.mkt" > "$work/receipts.mkt"
[ "$(tail -n 1 "$kernel")" = 'fn main() {}' ]
for module in branches focus; do sed '$d' "$kernel" >> "$work/$module.mkt"; done
for module do printf 'mod %s;\n' "$module"; done > "$work/main.mkt"
cat >> "$work/main.mkt" <<'MKT'
use receipts::receipt_kind;
use focused::focused_graph;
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
    let base = b"sha256:6c0b90a0f3f33a64a1eeff16f2f78016fd5a0f7455dcb94ff2574dff8af6505a";
    let goal = b"sha256:4401b845c7339ff3005380875bd07722ccdd398a2775805bcd2dfb89cd180a75";
    let id = b"lex::number_end#s38.invariant_preserved.1";
    // Statement mutations deliberately exercise the inner proof checker.
    if !bytes_equal(&mode, b"inner") && !matches_statement(&s, &goal) { return 2; }
    let mut level: usize = 5;
    if bytes_equal(&mode, b"original") { level = 4; }
    let kind = receipt_kind(&s, &evidence, &base, &goal, &id, level);
    if bytes_equal(&mode, b"matrix") {
        if kind != 13 { return 1; }
        let mut graph: Vec<u8> = vec_new();
        if !focused_graph(&s, &mut graph) { return 1; }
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
[ "$(wc -l < "$work/matrix")" -eq 2 ]
[ "$(sha "$work/matrix")" = 9806d3eaec94f5700257b53193eddc17d971a584cbd9e09df8b5ce7e2bc021bd ]
[ "$("$probe" "$statement" "$cert" original)" = 1 ]
[ "$("$probe" "$statement" "$cert" inner)" = 13 ]

head=$(sed 's/\[\[.*$//' "$cert")
first=$(sed 's/^.*\[\[//;s/\].*$//' "$cert")
second=$(sed 's/^.*\],\[//;s/\]\]}$//' "$cert")
refuse() {
    value=$("$probe" "$statement" "$work/changed" expanded)
    if [ "$value" != 0 ]; then echo "Expected strict refusal for $1, received $value" >&2; exit 1; fi
}
# A positive scalar multiple of either branch remains a valid witness.
twice=$(printf '%s' "$first" | tr '1' '2')
printf '%s[[%s],[%s]]}' "$head" "$twice" "$second" > "$work/changed"
[ "$("$probe" "$statement" "$work/changed" expanded)" = 13 ]

# Perturb even the zero coefficients. The widths are unequal. Neither a
# partial branch nor a permutation can stand in for the complete proof.
i=1
while [ "$i" -le 63 ]; do
    a=$first
    b=$second
    if [ "$i" -le 31 ]; then
        a=$(printf '%s' "$a" | awk -F, -v i="$i" 'BEGIN{OFS=","} {$i=$i+1; print}')
    else
        b=$(printf '%s' "$b" | awk -F, -v i="$((i-31))" 'BEGIN{OFS=","} {$i=$i+1; print}')
    fi
    printf '%s[[%s],[%s]]}' "$head" "$a" "$b" > "$work/changed"
    refuse "coefficient $i"
    i=$((i+1))
done
for weights in "[[$first]]" "[[$second],[$first]]" "[[$first],[$second],[$second]]" \
    "[[$first],[${second%,*}]]" "[[$first,0],[$second]]" "[[$first],[0$second]]" \
    "[[ $first],[$second]]" "[[$first],[-$second]]" "[[9223372036854775808,$first],[$second]]"; do
    printf '%s%s}' "$head" "$weights" > "$work/changed"
    refuse 'branch order, malformed weights or dimensions'
done
for edit in 's/sha256:6c/sha256:7c/' 's/sha256:44/sha256:a4/' 's/s38/s39/' 's/linear\/4/linear\/3/' 's/"profile"/"prepared":false,"profile"/' 's/}$//'; do
    changed=$(sed "$edit" "$cert")
    printf '%s' "$changed" > "$work/changed"
    refuse "$edit"
done
{ cat "$cert"; printf '\n'; } > "$work/changed"
refuse 'trailing LF'
for edit in 's/h142 : x2_i = t46_0/h142 : x2_i = (0 : Int)/' \
    's/h142 : x2_i = t46_0/h142 : False → (x2_i = t46_0)/' \
    's/(x0_start ≤ x2_i) ∧/(x2_i < x2_i) ∧/'; do
    changed=$(sed "$edit" "$statement")
    printf '%s' "$changed" > "$work/changed"
    if cmp -s "$work/changed" "$statement"; then exit 1; fi
    value=$("$probe" "$work/changed" "$cert" inner)
    [ "$value" = 0 ] || [ "$value" = 1 ] || exit 1
    rc=0
    "$probe" "$work/changed" "$cert" expanded > "$work/out" || rc=$?
    [ "$rc" = 2 ] && [ ! -s "$work/out" ] || exit 1
done
echo 'Focused witness passed, including 1,827 signed cells and 63 individual coefficient mutations.'

# Isolate the arithmetic rule using synthetic typed goals. The inner
# probe skips the outer statement hash solely for these changed goals.
miniature() {
    printf "%s" "$1" > "$work/goal"
    printf '%s%s}' "$head" "$2" > "$work/weights"
    value=$("$probe" "$work/goal" "$work/weights" inner)
    case "$3:$value" in
        prove:13|refuse:0|outside:1) ;;
        *) echo "Unexpected focused arithmetic result $value for $1" >&2; exit 1 ;;
    esac
}
num='∀ (x0_x : Int) (x0_r : Int),
  '
remainder="$num"'(h1 : (x0_x % (3 : Int)) = x0_r) →
  '
miniature "$remainder"'x0_r < (3 : Int)' '[[1,0,1,1,0]]' prove
miniature "$remainder"'x0_r < (2 : Int)' '[[1,0,1,1,0]]' refuse
miniature "$remainder"'(0 : Int) ≤ x0_r' '[[1,1,0,0,1]]' prove
miniature "$num"'(h1 : (x0_x % x0_x) = x0_r) →
  x0_r < (3 : Int)' '[[1,0,1,1,0]]' outside

values='∀ (x0_xs : List Int) (x0_i : Int) (x0_r : Int),
  '
range='(h1 : (0 : Int) ≤ x0_i) →
  (h2 : x0_i < (Makoto.Seq.len x0_xs)) →
  '
lookup='(Makoto.Seq.get (Makoto.Seq.update x0_xs x0_i (2 : Int)) x0_i) = x0_r) →
  (1 : Int) ≤ x0_r'
miniature "$values$range(h3 : $lookup" '[[1,0,0,0,1]]' prove
# Out of range the write cannot change the default zero.
miniature "$values(h1 : $lookup" '[[1,0,0,0,1]]' refuse
miniature "$values"'(h1 : (Makoto.Seq.get x0_xs (Makoto.Seq.len x0_xs)) = x0_r) →
  x0_r < (1 : Int)' '[[1,0,1]]' prove

branches='[[1,1,0,0,1,1],[1,1,0,0,1,1]]'
miniature "$num"'(h1 : (if (0 : Int) ≤ x0_x then x0_x else ((0 : Int) - x0_x)) = x0_r) →
  (0 : Int) ≤ x0_r' "$branches" prove
miniature "$num"'(h1 : (if (0 : Int) ≤ x0_x then ((0 : Int) - x0_x) else x0_x) = x0_r) →
  (0 : Int) ≤ x0_r' "$branches" refuse
echo 'Focused quotient, update, default read and conditional controls passed.'
