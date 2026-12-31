#!/bin/sh
# Recheck a released unprepared observation proof and every signed matrix
# cell without taking a matrix or an observer as input.
set -eu
seed=${1:?expected bootstrap compiler}
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
fixtures=$here/maintainer/observed-data
kernel=$here/../crates/kamotsu/src/native_proof/kernel.mkt
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-observed-data.XXXXXXXX")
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
[ "$(sha "$statement")" = 2f7106b6c3c21ceee8f42495a5e53a95e55050aeee7b38372fb509f5c71d46bf ]
[ "$(sha "$cert")" = bf51af857bf7d21aa2d3fe6f24b143d9f0661c9cdd187e7da3174fb814009993 ]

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
use observed::observed_graph;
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
    let goal = b"sha256:555cebb987cc9b94507905ba6f1a79aaa6d3f7c924f437d3c61fa0ac3f7e8cdb";
    let id = b"emit::emit_literal#s28.termination.1";
    // Statement mutations deliberately exercise the inner proof checker.
    if !bytes_equal(&mode, b"inner") && !matches_statement(&s, &goal) { return 2; }
    let mut level: usize = 4;
    if bytes_equal(&mode, b"original") { level = 3; }
    let kind = receipt_kind(&s, &evidence, &base, &goal, &id, level);
    if bytes_equal(&mode, b"matrix") {
        if kind != 12 { return 1; }
        let mut graph: Vec<u8> = vec_new();
        if !observed_graph(&s, &mut graph) { return 1; }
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
[ "$(sha "$work/matrix")" = 9b886d0a01bfca5713df817327fac87299e887ff1182b8ced6f500a681faa3e0 ]
[ "$("$probe" "$statement" "$cert" original)" = 1 ]
[ "$("$probe" "$statement" "$cert" inner)" = 12 ]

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
[ "$("$probe" "$statement" "$work/changed" expanded)" = 12 ]

# Perturb even the zero coefficients. The widths are unequal. Neither a
# partial branch nor a permutation can stand in for the complete proof.
i=1
while [ "$i" -le 74 ]; do
    a=$first
    b=$second
    if [ "$i" -le 33 ]; then
        a=$(printf '%s' "$a" | awk -F, -v i="$i" 'BEGIN{OFS=","} {$i=$i+1; print}')
    else
        b=$(printf '%s' "$b" | awk -F, -v i="$((i-33))" 'BEGIN{OFS=","} {$i=$i+1; print}')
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
for edit in 's/sha256:6c/sha256:7c/' 's/sha256:55/sha256:a5/' 's/s28/s29/' 's/linear\/4/linear\/3/' 's/"profile"/"prepared":false,"profile"/' 's/}$//'; do
    changed=$(sed "$edit" "$cert")
    printf '%s' "$changed" > "$work/changed"
    refuse "$edit"
done
{ cat "$cert"; printf '\n'; } > "$work/changed"
refuse 'trailing LF'
for edit in 's/h129 : x2_i = x0_next/h129 : x2_i = x1_i/' \
    's/h129 : x2_i = x0_next/h129 : False → (x2_i = x0_next)/' \
    's/(x0_stop - x2_i) < (x0_stop - x1_i)/(x0_stop - x1_i) < (x0_stop - x1_i)/'; do
    changed=$(sed "$edit" "$statement")
    printf '%s' "$changed" > "$work/changed"
    if cmp -s "$work/changed" "$statement"; then exit 1; fi
    value=$("$probe" "$work/changed" "$cert" inner)
    [ "$value" = 0 ] || [ "$value" = 1 ] || exit 1
    rc=0
    "$probe" "$work/changed" "$cert" expanded > "$work/out" || rc=$?
    [ "$rc" = 2 ] && [ ! -s "$work/out" ] || exit 1
done
echo 'Abstract witness passed, including 1,924 signed cells and 74 individual coefficient mutations.'
