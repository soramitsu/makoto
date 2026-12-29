#!/bin/sh
# Recheck a released scalar frame proof and every signed matrix
# cell without taking a matrix or an observer as input.
set -eu
seed=${1:?expected bootstrap compiler}
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
fixtures=$here/maintainer/scalar-frames
kernel=$here/../crates/kamotsu/src/native_proof/kernel.mkt
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-scalar-frames.XXXXXXXX")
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
[ "$(sha "$statement")" = 6783edac8ed8e15628fabffba41acc42c38aac119bdbc899b9305e3ee7390dd2 ]
[ "$(sha "$cert")" = 9488aef73846efc491edf649821d239fc020f7ada80ae99d3a23bb690360c985 ]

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
use focused::frame_graph;
use focused::frame_graph_as;
use focused::frame_graph_open;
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
    let mut extra: Vec<u8> = vec_new();
    if argument(4, &mut extra) {
        if bytes_equal(&extra, b"implication") {
            let frame_base = b"sha256:bf50351064bc240cdf2342d3a01e3be1f5174679f2ff25dc63c1a701bc44b9cb";
            let frame_goal = b"sha256:7a8748c95f1659e458fd6f50addb377c72c5a3ae75cf24fe588652b051907be8";
            let frame_id = b"symbols::type_code_in#s448.postcondition.2";
            if !bytes_equal(&mode, b"inner") && !matches_statement(&s, &frame_goal) { return 2; }
            let mut level3: usize = 19;
            if bytes_equal(&mode, b"original") { level3 = 18; }
            let kind3 = receipt_kind(&s, &evidence, &frame_base, &frame_goal, &frame_id, level3);
            if bytes_equal(&mode, b"matrix") {
                if kind3 != 18 { return 1; }
                let mut graph3: Vec<u8> = vec_new();
                if !frame_graph_open(&s, &mut graph3) || !matrices(&graph3) { return 1; }
            } else { print_uint(kind3 as u64); }
            return 0;
        }
        if !bytes_equal(&extra, b"range") { return 2; }
        let base2 = b"sha256:fecf8f56fc8d5cc193a47819c63b4e5dd13fdbaa9554747c98572ceda6955080";
        let goal2 = b"sha256:1972697bdf39a6b4ca1bdf3c590f6944cbfa49bb735f3a5216a459155ed8e95d";
        let id2 = b"symbols::type_code_in#s142.postcondition.4";
        if !bytes_equal(&mode, b"inner") && !matches_statement(&s, &goal2) { return 2; }
        let mut level2: usize = 12;
        if bytes_equal(&mode, b"original") { level2 = 11; }
        let kind2 = receipt_kind(&s, &evidence, &base2, &goal2, &id2, level2);
        if bytes_equal(&mode, b"matrix") {
            if kind2 != 18 { return 1; }
            let mut graph2: Vec<u8> = vec_new();
            if !frame_graph_as(true, &s, &mut graph2) || !matrices(&graph2) { return 1; }
        } else { print_uint(kind2 as u64); }
        return 0;
    }
    let base = b"sha256:e8defde5e3f823b83bdcb32c48e776f081967d1d6340d393c8c2174fd470c22c";
    let goal = b"sha256:2d2c4f3ab9b2dc19bada1c2ed479e6a7b6bdebb8ead1aaba334d3f9859a81db7";
    let id = b"symbols::indexed_record#s105.overflow.1";
    // Omit only the outer statement hash when testing alternate formulas.
    if !bytes_equal(&mode, b"inner") && !matches_statement(&s, &goal) { return 2; }
    let mut level: usize = 9;
    if bytes_equal(&mode, b"original") { level = 8; }
    let kind = receipt_kind(&s, &evidence, &base, &goal, &id, level);
    if bytes_equal(&mode, b"matrix") {
        if kind != 18 { return 1; }
        let mut graph: Vec<u8> = vec_new();
        if !frame_graph(&s, &mut graph) { return 1; }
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
[ "$(sha "$work/matrix")" = da1687e08c1682203b4d339802b9fb12d7870b4804c0c24b21b55e52d840d81f ]
[ "$("$probe" "$statement" "$cert" original)" = 1 ]
[ "$("$probe" "$statement" "$cert" expanded)" = 18 ]

prefix=$(sed 's/\[\[.*$//' "$cert")
first=$(sed 's/^.*\[\[//;s/\].*$//' "$cert")
second=$(sed 's/^.*\],\[//;s/\]\]}$//' "$cert")
evidence() {
    printf '%s' "$1" > "$work/changed"
    actual=$("$probe" "$statement" "$work/changed" expanded)
    if [ "$actual" != "$2" ]; then
        echo "Unexpected frame result $actual for $3" >&2
        exit 1
    fi
}
# Every entry in the 31- and 32-row branches matters. Scaling a
# whole branch by a positive factor remains valid.
twice=$(printf '%s' "$first" | tr '1' '2')
evidence "${prefix}[[$twice],[$second]]}" 18 rescale
i=1
while [ "$i" -le 63 ]; do
    a=$first
    b=$second
    if [ "$i" -le 31 ]; then
        a=$(printf '%s' "$a" | awk -F, -v i="$i" 'BEGIN{OFS=","} {$i=$i+1; print}')
    else
        b=$(printf '%s' "$b" | awk -F, -v i="$((i-31))" 'BEGIN{OFS=","} {$i=$i+1; print}')
    fi
    evidence "${prefix}[[$a],[$b]]}" 0 "weight $i"
    i=$((i+1))
done
for weights in "[[$first]]" "[[$second],[$first]]" "[[$first,0],[$second]]" \
    "[[$first],[$second],[1]]" "[[1]]" "[[-$first],[$second]]" \
    "[[9223372036854775808,$first],[$second]]"; do
    evidence "$prefix$weights}" 0 'weights or branch shape'
done
for edit in 's/sha256:e8/sha256:e7/' 's/sha256:2d/sha256:2c/' 's/s105/s106/' \
    's/linear\/4/linear\/3/' 's/"profile"/"prepared":false,"profile"/' \
    's/"frames"/"frame"/' 's/}$//'; do
    evidence "$(sed "$edit" "$cert")" 0 "$edit"
done
evidence "$(sed 's/"profile"/"prepared":true,"profile"/' "$cert")" 1 prepared
for edit in 's/h38 : (t8_0 = false)/h38 : (t8_0 = true)/' \
    's/h50 : (t11_2 = false)/h50 : (t11_2 = true)/' \
    's/h54 : t13_2 = false/h54 : t13_2 = true/' \
    's/x0_b > (33554434 : Int)/x0_b > (18446744073709551615 : Int)/' \
    's/x0_b = (Makoto.Seq.get x0_catalog t7_0)/x0_b = (Makoto.Seq.get x0_catalog t6_0)/'; do
    printf '%s' "$(sed "$edit" "$statement")" > "$work/changed"
    if cmp -s "$work/changed" "$statement"; then exit 1; fi
    [ "$("$probe" "$work/changed" "$cert" inner)" = 0 ]
    rc=0
    "$probe" "$work/changed" "$cert" expanded > "$work/out" || rc=$?
    [ "$rc" = 2 ] && [ ! -s "$work/out" ] || exit 1
done

# Omitting only the statement hash, test a proof by contradiction
# under a hypothetical Boolean assignment. This assignment must not
# persist if the experiment leaves the variable undetermined.
printf '%s' "${prefix}[[1,1]]}" > "$work/weights"
miniature() {
    printf '%s' "$1" > "$work/goal"
    actual=$("$probe" "$work/goal" "$work/weights" inner)
    if [ "$actual" != "$2" ]; then
        echo "Unexpected frame replay result $actual for $1" >&2
        exit 1
    fi
}
head='∀ (x0_n : Int) (x0_g : Bool) (x0_t : Bool) (x0_v : Bool),
  (h1 : (x0_g = true) → (x0_t = true)) →
  '
force='(h2 : (x0_g = true) → (x0_t = false)) →
  '
tail='(h3 : (x0_g = false) → (x0_n ≤ (3 : Int))) →
  x0_n < (4 : Int)'
miniature "$head$force$tail" 18
miniature "$head$force$(printf '%s' "$tail" | sed 's/x0_g/x0_v/')" 0
miniature "$head$force$(printf '%s' "$tail" | sed 's/3 : Int/4 : Int/')" 0
miniature "$head$(printf '%s' "$force" | sed 's/t = false/t = true/')$tail" 0
miniature "$head(h2 : x0_t = false) →
  $tail" 18
miniature "$head(h2 : x0_t = true) →
  $tail" 0
echo 'Scalar frame replay passed, including 756 signed cells, all 63 weight mutations, changed reads and guard controls.'

# The range hypothesis is universal. Instantiate it at the observed
# index, preserving both guards. The earlier profile omits the instance.
statement=$fixtures/range-statement
cert=$fixtures/range-certificate
[ "$(sha "$statement")" = 004d66b7bfb6389a35f89d46839d85a25afce122550dd1005656d4f6ca0272ea ]
[ "$(sha "$cert")" = e840a4ab472794be2e3a09d1a3a7864f6b92e87a23ed70ec2508432e33914c30 ]
[ "$("$probe" "$statement" "$cert" original range)" = 0 ]
[ "$("$probe" "$statement" "$cert" expanded range)" = 18 ]
"$probe" "$statement" "$cert" matrix range > "$work/matrix"
[ "$(wc -l < "$work/matrix")" -eq 2 ]
[ "$(sha "$work/matrix")" = 5600a73f3bfc5606988089b49f39859377781ab5debd10e4f0e9f1a72faac46f ]
prefix=$(sed 's/\[\[.*$//' "$cert")
first=$(sed 's/^.*\[\[//;s/\].*$//' "$cert")
second=$(sed 's/^.*\],\[//;s/\]\]}$//' "$cert")
i=1
while [ "$i" -le 75 ]; do
    a=$first
    b=$second
    if [ "$i" -le 37 ]; then
        a=$(printf '%s' "$a" | awk -F, -v i="$i" 'BEGIN{OFS=","} {$i=$i+1; print}')
    else
        b=$(printf '%s' "$b" | awk -F, -v i="$((i-37))" 'BEGIN{OFS=","} {$i=$i+1; print}')
    fi
    printf '%s' "${prefix}[[$a],[$b]]}" > "$work/changed"
    [ "$("$probe" "$statement" "$work/changed" expanded range)" = 0 ]
    i=$((i+1))
done
for edit in 's/"profile"/"prepared":true,"profile"/' 's/"frames"/"frame"/' 's/1972697b/1972697c/' 's/s142/s143/' 's/\[\[0,/[[/' 's/\]\]}/,0]]}/'; do
    printf '%s' "$(sed "$edit" "$cert")" > "$work/changed"
    expected=0
    case "$edit" in *prepared*) expected=1 ;; esac
    [ "$("$probe" "$statement" "$work/changed" expanded range)" = "$expected" ]
done

# Only the statement hash is omitted for these synthetic inner probes.
# The last row needs the instance's upper byte bound.
printf '%s' "${prefix}[[1,0,0,0,0,0,1]]}" > "$work/weights"
range_goal='∀ (x0_s : List Int) (x0_p : Int),
  (h1 : ((0 : Int) ≤ (Makoto.Seq.len x0_s)) ∧ (((Makoto.Seq.len x0_s) ≤ (18446744073709551615 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_s)) → (((0 : Int) ≤ (Makoto.Seq.get x0_s w0)) ∧ ((Makoto.Seq.get x0_s w0) ≤ (255 : Int))))))) →
  (h2 : ((0 : Int) ≤ x0_p) ∧ (x0_p ≤ (18446744073709551615 : Int))) →
  (h3 : x0_p < (Makoto.Seq.len x0_s)) →
  (Makoto.Seq.get x0_s x0_p) < (256 : Int)'
printf '%s' "$range_goal" > "$work/goal"
[ "$("$probe" "$work/goal" "$work/weights" inner range)" = 18 ]
for edit in 's/256 : Int/255 : Int/' 's/≤ x0_p/≤ (0 : Int)/' 's/x0_p </x0_p ≤/' \
    's/255 : Int/18446744073709551615 : Int/' \
    's/get x0_s x0_p/get x0_s (x0_p + (1 : Int))/'; do
    printf '%s' "$(printf '%s' "$range_goal" | sed "$edit")" > "$work/changed"
    if cmp -s "$work/changed" "$work/goal"; then exit 1; fi
    [ "$("$probe" "$work/changed" "$work/weights" inner range)" = 0 ]
done
# An unsupported binder shape must leave only the envelope decoded.
# With statement authentication enabled these altered bytes must fail.
for edit in 's/w0 </w0 ≤/' 's/get x0_s w0/get x0_s x0_p/'; do
    printf '%s' "$(printf '%s' "$range_goal" | sed "$edit")" > "$work/changed"
    [ "$("$probe" "$work/changed" "$work/weights" inner range)" = 1 ]
    rc=0
    "$probe" "$work/changed" "$work/weights" expanded range > "$work/out" || rc=$?
    [ "$rc" = 2 ] && [ ! -s "$work/out" ] || exit 1
done
echo 'Guarded range replay passed, including 1125 signed cells, all 75 weight mutations and false, shifted and unguarded controls.'

# Right introduction moves the equality at the head of the conclusion
# into the final hypothesis, before guard propagation and selection.
statement=$fixtures/implication-statement
cert=$fixtures/implication-certificate
[ "$(sha "$statement")" = 2fddbbc3971b43762dd9ebc04344c387a02a195bfa1288de3725a435f8112679 ]
[ "$(sha "$cert")" = 4d41ffe771f71af41a2f35b513b7e478893153a70f3aae0633edf70d95d25e6a ]
[ "$("$probe" "$statement" "$cert" original implication)" = 0 ]
[ "$("$probe" "$statement" "$cert" expanded implication)" = 18 ]
"$probe" "$statement" "$cert" matrix implication > "$work/matrix"
[ "$(wc -l < "$work/matrix")" -eq 1 ]
awk -F, '$1 != 25 || NF != 1 + 3 * 51 * 25 {exit 1}' "$work/matrix"
[ "$(sha "$work/matrix")" = ffd95bd9f7831a9046d71c93b1cd8e490d7bd2486ce3ace499a13a0cdc3cfb24 ]
prefix=$(sed 's/\[\[.*$//' "$cert")
row=$(sed 's/^.*\[\[//;s/\].*$//' "$cert")
i=1
while [ "$i" -le 51 ]; do
    modified=$(printf '%s' "$row" | awk -F, -v i="$i" 'BEGIN{OFS=","} {$i=$i+1; print}')
    printf '%s' "$prefix[[$modified]]}" > "$work/changed"
    [ "$("$probe" "$statement" "$work/changed" expanded implication)" = 0 ]
    i=$((i+1))
done
for edit in 's/\[\[0,/[[/' 's/\]\]}/,0]]}/' 's/s448/s449/' 's/7a8748c9/7a8748c8/'; do
    printf '%s' "$(sed "$edit" "$cert")" > "$work/changed"
    [ "$("$probe" "$statement" "$work/changed" expanded implication)" = 0 ]
done
printf '%s' "$(sed 's/(34 : Int)/(400000000 : Int)/' "$statement")" > "$work/changed"
[ "$("$probe" "$work/changed" "$cert" inner implication)" = 0 ]
rc=0
"$probe" "$work/changed" "$cert" expanded implication > "$work/out" || rc=$?
[ "$rc" = 2 ] && [ ! -s "$work/out" ] || exit 1

# Only the right spine may be introduced. The guard of a nested
# implication in the antecedent supplies no unconditional fact.
head='∀ (x0_n : Int),
  (h1 : ((0 : Int) ≤ x0_n) ∧ (x0_n ≤ (255 : Int))) →
  '
printf '%s' "$head(x0_n < (7 : Int)) → ((x0_n < (3 : Int)) → (x0_n < (4 : Int)))" > "$work/goal"
printf '%s' "$prefix[[1,0,0,0,1]]}" > "$work/weights"
[ "$("$probe" "$work/goal" "$work/weights" inner implication)" = 18 ]
printf '%s' "$head((x0_n < (3 : Int)) → (x0_n < (1 : Int))) → (x0_n < (4 : Int))" > "$work/goal"
[ "$("$probe" "$work/goal" "$work/weights" inner implication)" = 0 ]
printf '%s' "$prefix[[1,0,0,1]]}" > "$work/weights"
[ "$("$probe" "$work/goal" "$work/weights" inner implication)" = 0 ]
echo 'Implication frame replay matched all 1275 signed cells and rejected 51 weight mutations, malformed envelopes and altered guards.'
