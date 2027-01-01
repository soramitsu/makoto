#!/bin/sh
# Recheck released unprepared contextual and grounded proofs and every signed matrix
# cell without taking a matrix or an observer as input.
set -eu
seed=${1:?expected bootstrap compiler}
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
fixtures=$here/maintainer/context-data
kernel=$here/../crates/kamotsu/src/native_proof/kernel.mkt
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-context-data.XXXXXXXX")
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
[ "$(sha "$statement")" = 6e095224bf6fa456bc211b776aa6072d881c148f87c1123939ba87206629b6a0 ]
[ "$(sha "$cert")" = 8f22135c7a8b3bb8913354bee5ba973e12985b8fde9354c768a53c3e9b4a9e4a ]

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
use focused::contextual_graph;
use focused::grounded_graph;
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
    if bytes_equal(&mode, b"grounded") || bytes_equal(&mode, b"grounded-matrix")
        || bytes_equal(&mode, b"grounded-original") || bytes_equal(&mode, b"grounded-inner") {
        let base = b"sha256:e8defde5e3f823b83bdcb32c48e776f081967d1d6340d393c8c2174fd470c22c";
        let goal = b"sha256:f24e861608e5805bf7fb612ade5b26e80e1fdf5ffd686cda7585e47a120fbd21";
        let id = b"lex::lex_suffix#s85.overflow.1";
        if !bytes_equal(&mode, b"grounded-inner") && !matches_statement(&s, &goal) { return 2; }
        let mut level: usize = 7;
        if bytes_equal(&mode, b"grounded-original") { level = 6; }
        let kind = receipt_kind(&s, &evidence, &base, &goal, &id, level);
        if bytes_equal(&mode, b"grounded-matrix") {
            if kind != 16 { return 1; }
            let mut graph: Vec<u8> = vec_new();
            if !grounded_graph(&s, &mut graph) || !matrices(&graph) { return 1; }
        } else { print_uint(kind as u64); }
        return 0;
    }
    let base = b"sha256:d80a9a75a8be3edc89edeb9f9859404d6da96bf0b7f56328efbf4a8fe02cf5fc";
    let goal = b"sha256:8f1268771e6ea97e034faed691500b5304088e411fdb5d649b25309b46f148ba";
    let id = b"number::number_read#s24.overflow.1";
    // Statement mutations deliberately exercise the inner proof checker.
    if !bytes_equal(&mode, b"inner") && !matches_statement(&s, &goal) { return 2; }
    let mut level: usize = 6;
    if bytes_equal(&mode, b"original") { level = 5; }
    let kind = receipt_kind(&s, &evidence, &base, &goal, &id, level);
    if bytes_equal(&mode, b"matrix") {
        if kind != 14 { return 1; }
        let mut graph: Vec<u8> = vec_new();
        if !contextual_graph(&s, &mut graph) { return 1; }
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
[ "$(sha "$work/matrix")" = 868f78e9a16af6c1b4e347637ba0ea62b3b8289dfa20041e8c9b37f68fb44978 ]
[ "$("$probe" "$statement" "$cert" original)" = 1 ]
[ "$("$probe" "$statement" "$cert" inner)" = 14 ]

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
[ "$("$probe" "$statement" "$work/changed" expanded)" = 14 ]

# Perturb even the zero coefficients. The widths are unequal. Neither a
# partial branch nor a permutation can stand in for the complete proof.
i=1
while [ "$i" -le 93 ]; do
    a=$first
    b=$second
    if [ "$i" -le 55 ]; then
        a=$(printf '%s' "$a" | awk -F, -v i="$i" 'BEGIN{OFS=","} {$i=$i+1; print}')
    else
        b=$(printf '%s' "$b" | awk -F, -v i="$((i-55))" 'BEGIN{OFS=","} {$i=$i+1; print}')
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
for edit in 's/sha256:d8/sha256:d7/' 's/sha256:8f/sha256:a4/' 's/s24/s25/' 's/linear\/4/linear\/3/' 's/"profile"/"prepared":false,"profile"/' 's/}$//'; do
    changed=$(sed "$edit" "$cert")
    printf '%s' "$changed" > "$work/changed"
    refuse "$edit"
done
{ cat "$cert"; printf '\n'; } > "$work/changed"
refuse 'trailing LF'
prepared=$(sed 's/"profile"/"prepared":true,"profile"/' "$cert")
printf '%s' "$prepared" > "$work/changed"
[ "$("$probe" "$statement" "$work/changed" expanded)" = 1 ]

for edit in 's/h28 : t6_2 = false/h28 : t6_2 = true/' \
    's/h39 : t14_0 = (Makoto.Seq.get x0_s t13_0)/h39 : False → (t14_0 = (Makoto.Seq.get x0_s t13_0))/' \
    's/t14_0 - (48 : Int)/t14_0 - (49 : Int)/g'; do
    changed=$(sed "$edit" "$statement")
    printf '%s' "$changed" > "$work/changed"
    if cmp -s "$work/changed" "$statement"; then exit 1; fi
    value=$("$probe" "$work/changed" "$cert" inner)
    [ "$value" = 0 ] || [ "$value" = 1 ] || exit 1
    rc=0
    "$probe" "$work/changed" "$cert" expanded > "$work/out" || rc=$?
    [ "$rc" = 2 ] && [ ! -s "$work/out" ] || exit 1
done
echo 'Contextual witness passed, including 2,418 signed cells and 93 individual coefficient mutations.'

# The inner probe omits only the statement hash for these typed formulas.
# In particular, an explicit vector capacity need not equal its length.
miniature() {
    printf '%s' "$1" > "$work/goal"
    printf '%s%s}' "$head" "$2" > "$work/weights"
    value=$("$probe" "$work/goal" "$work/weights" inner)
    case "$3:$value" in
        prove:14|refuse:0|outside:1) ;;
        *) echo "Unexpected contextual result $value for $1" >&2; exit 1 ;;
    esac
}
choice='∀ (x0_x : Int),
  (if (0 : Int) ≤ (1 : Int) then (2 : Int) else (3 : Int))'
miniature "$choice = (2 : Int)" '[[1]]' prove
miniature "$choice = (3 : Int)" '[[1]]' outside
vector='({ elems := ([(1 : Int)] : List Int), cap := (2 : Int) } : Makoto.V2.Vec Int)'
miniature "(Makoto.V2.cap $vector) = (2 : Int)" '[[1]]' prove
miniature "(Makoto.V2.cap $vector) = (1 : Int)" '[[1]]' outside
miniature "(Makoto.Seq.len ($vector.elems)) = (1 : Int)" '[[1]]' prove
miniature "(Makoto.Seq.len ($vector.elems)) = (2 : Int)" '[[1]]' outside
guard='∀ (x0_x : Int),
  (h1 : x0_x = (2 : Int)) →
  '
miniature "${guard}x0_x = (2 : Int)" '[[1]]' prove
miniature "${guard}x0_x = (2 : Int)" '[[0]]' refuse
miniature "${guard}x0_x = (3 : Int)" '[[1]]' refuse
echo 'Contextual conditional, literal projection and substitution controls passed.'

# A second compiler release uses grounded propagation to check both
# byte-index overflow branches, with 16 and 17 rows respectively.
fixtures=$here/maintainer/grounded-data
statement=$fixtures/statement
cert=$fixtures/certificate
[ "$(sha "$statement")" = 0b5a15924a26091beb69a5d63bf599afb265ea90757b31d2f08295435b9d05d0 ]
[ "$(sha "$cert")" = 05564df7cb9bf3a8310c4155f74eb7c559a5f53cb58a105815cc738c1e5776b7 ]
"$probe" "$statement" "$cert" grounded-matrix > "$work/matrix"
[ "$(wc -l < "$work/matrix")" -eq 2 ]
[ "$(sha "$work/matrix")" = 79045c488c37413a9d0ed6cb89bb8f0badc947731c6765536ac5497771c77a3f ]
[ "$("$probe" "$statement" "$cert" grounded-original)" = 1 ]
[ "$("$probe" "$statement" "$cert" grounded)" = 16 ]
head=$(sed 's/\[\[.*$//' "$cert")
i=1
while [ "$i" -le 33 ]; do
    # Only commas in the weight arrays count toward the coefficient index.
    w=$(sed 's/.*"weights"://' "$cert" | awk -F, -v i="$i" 'BEGIN{OFS=","}
        {if ($i ~ /1/) sub(/1/,"2",$i); else sub(/0/,"1",$i);print}')
    printf '%s%s' "$head" "$w" > "$work/changed"
    [ "$("$probe" "$statement" "$work/changed" grounded)" = 0 ]
    i=$((i+1))
done
for edit in 's/s85/s84/' 's/linear\/4/linear\/3/' 's/\],\[.*/]]}/' 's/\]\]}/,0]]}/' 's/\[\[1/[[01/'; do
    changed=$(sed "$edit" "$cert")
    printf '%s' "$changed" > "$work/changed"
    [ "$("$probe" "$statement" "$work/changed" grounded)" = 0 ]
done
prepared=$(sed 's/"profile"/"prepared":true,"profile"/' "$cert")
printf '%s' "$prepared" > "$work/changed"
[ "$("$probe" "$statement" "$work/changed" grounded)" = 1 ]
changed=$(sed 's/((0 : Int) ≤ (x1_i +/((2 : Int) ≤ (x1_i +/' "$statement")
printf '%s' "$changed" > "$work/changed"
[ "$("$probe" "$work/changed" "$cert" grounded-inner)" = 0 ]
rc=0
"$probe" "$work/changed" "$cert" grounded > "$work/out" || rc=$?
[ "$rc" = 2 ] && [ ! -s "$work/out" ] || exit 1

grounded() {
    printf '%s' "$1" > "$work/goal"
    printf '%s%s}' "$head" "$2" > "$work/weights"
    value=$("$probe" "$work/goal" "$work/weights" grounded-inner)
    case "$3:$value" in
        prove:16|refuse:0|outside:1) ;;
        *) echo "Unexpected grounded result $value for $1" >&2; exit 1 ;;
    esac
}
params='∀ (x0_x : Int) (x0_p : Bool) (x0_q : Bool),
  '
chain="${params}"'(h1 : (x0_p = true) → (x0_x = (3 : Int))) →
  (h2 : x0_p = x0_q) →
  '
conclusion='x0_x = (3 : Int)'
grounded "${chain}(h3 : x0_q = true) →
  $conclusion" '[[1]]' prove
grounded "${chain}(h3 : x0_q = false) →
  $conclusion" '[[1]]' refuse
grounded "$chain$conclusion" '[[1]]' outside
grounded "${params}(h1 : (x0_p = false) ∨ ($conclusion)) →
  (h2 : x0_p = true) →
  $conclusion" '[[1]]' prove
grounded "${params}(h1 : x0_x = (2 : Int)) →
  (h2 : $conclusion) →
  $conclusion" '[[1]]' outside
seq='∀ (x0_arr : List Int) (x0_i : Int),
  (h1 : x0_arr = (List.replicate (4 : Nat) (2 : Int))) →
  (h2 : x0_i = (4 : Int)) →
  '
grounded "${seq}(Makoto.Seq.get x0_arr x0_i) = (0 : Int)" '[[1]]' prove
grounded "${seq}(Makoto.Seq.get x0_arr x0_i) = (2 : Int)" '[[1]]' outside
grounded "${seq}(Makoto.Seq.len x0_arr) = (4 : Int)" '[[1]]' prove
echo 'Grounded witnesses passed, including 495 signed cells, 33 multiplier mutations and propagation controls.'
