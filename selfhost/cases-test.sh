#!/bin/sh
# Recheck an eight-leaf unprepared cases proof and every signed matrix
# cell without taking a matrix or an observer as input.
set -eu
seed=${1:?expected bootstrap compiler}
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
fixtures=$here/maintainer/boolean-cases
kernel=$here/../crates/kamotsu/src/native_proof/kernel.mkt
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-boolean-cases.XXXXXXXX")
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
[ "$(sha "$statement")" = 15adaf4f1e09650106f8963448d78932ed52515719c27c96ea16575c2a5e28a0 ]
[ "$(sha "$cert")" = 39fd3389cfbf6e208d9bc92c610697b95351f0125068209d0dfb47ca64869b9c ]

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
use focused::boolean_case_graph;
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
    let base = b"sha256:e8defde5e3f823b83bdcb32c48e776f081967d1d6340d393c8c2174fd470c22c";
    let goal = b"sha256:5513c8ef94c82dd5b2ee7ce0b8739a69c88636088aff4070970e7f5570a06d0a";
    let id = b"expr::type_expression#s1044.postcondition.1";
    // Omit only the outer statement hash when testing alternate formulas.
    if !bytes_equal(&mode, b"inner") && !matches_statement(&s, &goal) { return 2; }
    let mut level: usize = 8;
    if bytes_equal(&mode, b"original") { level = 7; }
    let kind = receipt_kind(&s, &evidence, &base, &goal, &id, level);
    if bytes_equal(&mode, b"matrix") {
        if kind != 17 { return 1; }
        let mut graph: Vec<u8> = vec_new();
        if !boolean_case_graph(&s, true, &mut graph) { return 1; }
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
[ "$(sha "$work/matrix")" = 7fba70ade1f3834a2411103172eb341ace98dea6387a8feadd2cb1707a7ffc52 ]
[ "$("$probe" "$statement" "$cert" original)" = 1 ]
[ "$("$probe" "$statement" "$cert" expanded)" = 17 ]

prefix=$(sed 's/\[\[.*$//' "$cert")
grounded=$(sed 's/^.*\[\[//;s/\].*$//' "$cert")
others='[1],[1],[1],[1],[1],[1],[1]'
evidence() {
    printf '%s' "$1" > "$work/changed"
    actual=$("$probe" "$statement" "$work/changed" expanded)
    if [ "$actual" != "$2" ]; then
        echo "Expected result $2 for $3, received $actual" >&2
        exit 1
    fi
}

# Positive rescalings preserve contradiction. Changing any one of
# these twenty coefficients breaks this particular released witness.
twice=$(printf '%s' "$grounded" | tr '1' '2')
evidence "${prefix}[[$twice],$others]}" 17 rescale
i=1
while [ "$i" -le 20 ]; do
    changed=$(printf '%s' "$grounded" | awk -F, -v i="$i" 'BEGIN{OFS=","} {$i=$i+1; print}')
    evidence "${prefix}[[$changed],$others]}" 0 "grounded coefficient $i"
    i=$((i+1))
done
i=1
while [ "$i" -le 7 ]; do
    changed=$(printf '%s' "$others" | awk -F, -v i="$i" 'BEGIN{OFS=","} {$i="[0]"; print}')
    evidence "${prefix}[[$grounded],$changed]}" 0 "singleton $i"
    i=$((i+1))
done
for weights in "[$grounded],[1]" "[1],[$grounded],$others" "[$grounded],$others,[1]" \
    "$others,[$grounded]" "[$grounded,0],$others" "[1],$others" "[-$grounded],$others" \
    "[9223372036854775808,$grounded],$others" "[$grounded],[1,0],[1],[1],[1],[1],[1],[1]"; do
    evidence "${prefix}[$weights]}" 0 'branch count, order or shape'
done
for edit in 's/sha256:e8/sha256:e7/' 's/sha256:55/sha256:56/' 's/s1044/s1045/' \
    's/linear\/4/linear\/3/' 's/"profile"/"prepared":false,"profile"/' \
    's/"congruence"/"unknown"/' 's/}$//'; do
    evidence "$(sed "$edit" "$cert")" 0 "$edit"
done
# Other well-formed shapes stay decoded only.
for edit in 's/"profile"/"prepared":true,"profile"/' 's/"congruence"/"bounds"/' \
    's/"congruence","bounds"/"bounds","congruence"/' 's/"cases"/"case_components"/'; do
    evidence "$(sed "$edit" "$cert")" 1 "$edit"
done

for edit in 's/h24 : t4_2 = false/h24 : t4_2 = true/' \
    's/h14 : (t0_0 = false)/h14 : (t0_0 = true)/' \
    's/h20 : (t1_2 = false)/h20 : (t1_2 = true)/' \
    's/h12 : (t0_0 = false)/h12 : (t0_0 = true)/' \
    's/x0_limit > (Makoto.Seq.len x0_s)/x0_limit ≥ (Makoto.Seq.len x0_s)/'; do
    printf '%s' "$(sed "$edit" "$statement")" > "$work/changed"
    if cmp -s "$work/changed" "$statement"; then exit 1; fi
    [ "$("$probe" "$work/changed" "$cert" inner)" = 1 ]
    rc=0
    "$probe" "$work/changed" "$cert" expanded > "$work/out" || rc=$?
    [ "$rc" = 2 ] && [ ! -s "$work/out" ] || exit 1
done

# The all-singleton variant still needs a proof on each of eight
# branches. Omit only the outer statement hash for these synthetic goals.
single=$(printf '%s' "$prefix" | sed 's/"grounded"/"congruence"/')
printf '%s' "${single}[[1],$others]}" > "$work/single"
miniature() {
    printf '%s' "$1" > "$work/goal"
    actual=$("$probe" "$work/goal" "$work/single" inner)
    if [ "$actual" != "$2" ]; then
        echo "Unexpected result $actual for $1" >&2
        exit 1
    fi
}
binders='∀ (x0_a : Bool) (x0_b : Bool) (x0_c : Bool) (x0_i : Int),'
splits='  (h1 : (x0_a = true) ∨ (x0_a = false)) →
  (h2 : (x0_b = true) ∨ (x0_b = false)) →
  (h3 : (x0_c = true) ∨ (x0_c = false)) →'
premises="$binders
$splits
  "
miniature "$premises(x0_a = true) ∨ (x0_a = false)" 17
miniature "$premises(x0_a = true) ∨ (x0_c = false)" 1
miniature "$premises((x0_a = true) ∧ (x0_b = true)) → (x0_c = false)" 1
miniature "$premises((x0_a = false) ∧ (x0_b = false)) → (x0_c = true)" 1
miniature "${premises}False" 1
# Each of these claims fails on precisely one of the eight leaves.
for a in true false; do
    for b in true false; do
        for c in true false; do
            miniature "$premises((x0_a = $a) ∧ ((x0_b = $b) ∧ (x0_c = $c))) → False" 1
        done
    done
done
guarded="$premises(h4 : (x0_a = true) → (x0_i = (0 : Int))) →
  "
miniature "$guarded(x0_a = true) → (x0_i = (0 : Int))" 17
miniature "${guarded}x0_i = (0 : Int)" 1
# Do not extract splits from a guarded hypothesis or silently skip
# unsupported earlier literal alternatives.
for edit in 's/(h1 : /&(False → True) ∨ /' 's/(h1 : /&False → /' \
    's/x0_a = false/x0_a = true/' 's/x0_a = false/x0_b = false/'; do
    part=$(printf '%s' "$splits" | sed "$edit")
    miniature "$binders
$part
  True" 1
done
miniature "$binders
  (h1 : (x0_i = (1 : Int)) ∨ (x0_i = (2 : Int))) →
  (h2 : (x0_a = true) ∨ (x0_a = false)) →
  (h3 : (x0_b = true) ∨ (x0_b = false)) →
  (h4 : (x0_c = true) ∨ (x0_c = false)) →
  True" 1
echo 'Boolean cases replay passed, including 680 grounded cells, 7 constant rows, 27 weight mutations and false claims.'
