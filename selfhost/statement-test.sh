#!/bin/sh
# Offline controls for the Ukehi statement checker. The small identity
# records below isolate goal and base binding from artifact authentication.
set -eu
compiler=${1:?supply the path to the Makoto bootstrap compiler}
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-statements.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM

cat > "$tmp/main.mkt" <<'MKT'
mod binding;
mod claim;
mod ranges;
mod lower;
mod logic;
mod reduce;
mod statement;
mod variant;
mod bundle;
mod digest;
mod files;
mod witness;
use binding::bind_statements;
use binding::statement_stop;
use claim::establish_statement;
use claim::verify_statement;
use ranges::bounds_only;
use lower::statement_graph;
use files::bytes_equal;
use bundle::bundle_end;
use bundle::bundle_field;
use bundle::bundle_hex;
use files::argument;
use files::argument_absent;
use files::read_file;
use statement::read_statements;

fn one_statement(s: &[u8], statements: &[u8], cert: &[u8]) -> bool uses alloc {
    if bundle_end(&s, 0) != s.len() { return false; }
    let first: usize = bind_statements(&s, &statements);
    if first >= statements.len() { return false; }
    let id: usize = statement_stop(&statements, first);
    let end: usize = statement_stop(&statements, id + 1);
    if end + 1 != statements.len() { return false; }
    let base: usize = bundle_field(&s, 0, b"base");
    let items: usize = bundle_field(&s, 0, b"obligations");
    let goal: usize = bundle_field(&s, items + 1, b"goal");
    if bundle_hex(&s, base) == 0 || bundle_hex(&s, goal) == 0 { return false; }
    return verify_statement(&statements[id + 1..end], &cert, &s[base + 1..base + 72],
        &s[goal + 1..goal + 72], &statements[first..id]);
}

fn main() -> u8 uses alloc, env, fs {
    let mut path: Vec<u8> = vec_new();
    let mut data: Vec<u8> = vec_new();
    if !argument(1, &mut path) || !read_statements(&path, &mut data) { return 2; }
    if argument_absent(2) {
        if establish_statement(&data) { return 0; }
        return 1;
    }
    if argument_absent(3) {
        let mut mode: Vec<u8> = vec_new();
        if !argument(2, &mut mode) { return 2; }
        if bytes_equal(&mode, b"bounds") {
            if bounds_only(&data) { return 0; }
            return 1;
        }
        let mut reference: Vec<u8> = vec_new();
        let mut first: Vec<u8> = vec_new();
        let mut second: Vec<u8> = vec_new();
        if !read_file(&mode, &mut reference) || !statement_graph(&reference, false, &mut first) { return 2; }
        if statement_graph(&data, false, &mut second) && bytes_equal(&first, &second) { return 0; }
        return 1;
    }
    let mut meta_path: Vec<u8> = vec_new();
    let mut cert_path: Vec<u8> = vec_new();
    let mut meta: Vec<u8> = vec_new();
    let mut cert: Vec<u8> = vec_new();
    if !argument(2, &mut meta_path) || !argument(3, &mut cert_path)
        || !read_file(&meta_path, &mut meta) || !read_file(&cert_path, &mut cert) { return 2; }
    if one_statement(&meta, &data, &cert) { return 0; }
    return 1;
}
MKT
set -- binding claim ranges lower logic reduce statement variant bundle digest files witness
for module do
    cp "$here/tools/$module.mkt" "$tmp/"
    if [ -f "$here/tools/$module.spec.mkt" ]; then
        cp "$here/tools/$module.spec.mkt" "$tmp/"
    fi
done
"$here/input.sh" "$tmp" "$@" > "$tmp/check.mkt"
"$compiler" < "$tmp/check.mkt" > "$tmp/check.c"
"${CC:-cc}" -std=c11 -O2 -Werror=return-type "$tmp/check.c" -o "$tmp/check"

expect() {
    label=$1
    want=$2
    shift 2
    status=0
    "$tmp/check" "$tmp/input" "$@" || status=$?
    if [ "$status" != "$want" ]; then
        echo "Statement check failed for $label (got $status, expected $want)" >&2
        exit 1
    fi
}

claim() {
    printf '%b' "$3" > "$tmp/input"
    expect "$1" "$2"
    case $1 in
        cell-*) expect "$1-interval" "$2" bounds ;;
    esac
}

# A wide statement can use its last declared variable. Reject duplicates,
# free names, false conclusions and one more than the binder limit.
wide=$(awk 'BEGIN {for (i=0;i<1024;i++) printf " (x%d : Int)",i}')
claim binder-limit 0 "∀$wide,\n  x1023 = x1023"
claim binder-overflow 1 "∀$wide (x1024 : Int),\n  x1024 = x1024"
claim binder-free 1 "∀$wide,\n  x1024 = x1024"
claim binder-false 1 "∀$wide,\n  x1023 = x0"
claim binder-collision 1 "∀$wide (x0 : Int),\n  x0 = x0"

# A statement archive can cross the former 128 MiB limit. A full
# 192 MiB archive is readable but fails as an individual statement.
# One extra byte must fail at the reader, before any parsing.
dd if=/dev/zero of="$tmp/input" bs=1048576 count=128 2>/dev/null
printf x >> "$tmp/input"
expect archive-past-old-limit 1
dd if=/dev/zero of="$tmp/input" bs=1048576 count=192 2>/dev/null
expect archive-byte-limit 1
printf x >> "$tmp/input"
expect archive-too-large 2
claim bool 0 '(true = false) → ((1 : Int) = (0 : Int))'
claim proposition 0 'True'
claim proposition-false 1 'False'
claim distinct-sorts 1 'True = true'
claim projection 0 '∀ (cw4_0 : Makoto.V2.Vec Int) (x0 : Makoto.V2.Vec Int),\n  (h1 : cw4_0 = x0) →\n  cw4_0.elems = x0.elems'
claim missing-vector-equality 1 '∀ (cw4_0 : Makoto.V2.Vec Int) (x0 : Makoto.V2.Vec Int),\n  cw4_0.elems = x0.elems'
claim wrong-projection 1 '∀ (x0 : Int),\n  x0.elems = x0.elems'
claim wrong-cap 1 '∀ (x0 : List Int),\n  (Makoto.V2.cap x0) = (Makoto.V2.cap x0)'
claim different-functions 1 '∀ (x0 : Int),\n  (Makoto.band (64 : Nat) false x0 (1 : Int)) = (Makoto.bor (64 : Nat) false x0 (1 : Int))'
claim option 0 '∀ (cr0 : Option Int),\n  (h1 : ∀ w0 : Int, (cr0 = (some w0)) → (((0 : Int) ≤ w0) ∧ (w0 ≤ (255 : Int)))) →\n  cr0 = cr0'
claim wrong-binder 1 '∀ (cr0 : Option Int),\n  (h1 : ∀ w0 : Int, (cr0 = (some w0)) → (((0 : Int) ≤ w0) ∧ (w0 ≤ (256 : Int)))) →\n  cr0 = cr0'
claim escaped-binder 1 '∀ (cr0 : Option Int),\n  (h1 : ∀ w0 : Int, (cr0 = (some w0)) → (((0 : Int) ≤ w0) ∧ (w0 ≤ (255 : Int)))) →\n  cr0 = (some w0)'
claim false-bool 1 '(true = true) → ((1 : Int) = (0 : Int))'
claim negative 0 '((0 : Int) - (1 : Int)) < (0 : Int)'
claim wrong-sign 1 '((0 : Int) - (1 : Int)) ≥ (0 : Int)'
claim overflow 1 '(1 : Int) = (18446744073709551616 : Int)'
claim trailing 1 '(1 : Int) = (1 : Int) junk'
claim type-error 1 '(1 : Int) = true'
claim shadow 1 '∀ (x0_x : Int) (x0_x : Int),\n  x0_x = x0_x'
claim unbound 1 '∀ (x0_x : Int),\n  x0_y = x0_y'
xs='([(97 : Int), (98 : Int)] : List Int)'
claim index 0 "(Makoto.Seq.get $xs (1 : Int)) = (98 : Int)"
claim wrong-index 1 "(Makoto.Seq.get $xs (0 : Int)) = (98 : Int)"
claim default 0 "(Makoto.Seq.get $xs (2 : Int)) = (0 : Int)"
range="(∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len $xs)) → (((0 : Int) ≤ (Makoto.Seq.get $xs w0)) ∧ ((Makoto.Seq.get $xs w0) ≤ (255 : Int)))))"
claim universal 0 "$range"
claim too-large 1 "$(printf '%s' "$range" | sed 's/98/256/g')"
claim mixed-lists 1 "$(printf '%s' "$range" | sed 's/98/256/')"
claim wrong-guard 1 "$(printf '%s' "$range" | sed 's/w0 </w0 ≤/')"
wide=$(printf '%s' "$range" | sed 's/98/256/g;s/255/18446744073709551615/')
claim literal-words 0 "$wide"
claim unsupported-ceiling 1 "$(printf '%s' "$wide" | sed 's/18446744073709551615/127/')"
word_range='(∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (8192 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_s w0)) ∧ ((Makoto.Seq.get x0_s w0) ≤ (18446744073709551615 : Int)))))'
word_premise="∀ (x0_s : List Int),\n  (h1 : $word_range) →\n  "
claim fixed-words 0 "$word_premise$word_range"
claim extended-range 1 "$word_premise$(printf '%s' "$word_range" | sed 's/8192/8193/')"
claim arbitrary-words 1 "∀ (x0_s : List Int),\n  $word_range"
repeated='(List.replicate (8192 : Nat) (0 : Int))'
updated="(Makoto.Seq.update $repeated (2 : Int) (3 : Int))"
claim repeated 0 "$updated = $updated"
claim changed-index 1 "$updated = (Makoto.Seq.update $repeated (1 : Int) (3 : Int))"
claim changed-value 1 "$updated = (Makoto.Seq.update $repeated (2 : Int) (1 : Int))"
claim changed-length 1 "$repeated = (List.replicate (8191 : Nat) (0 : Int))"
claim wrong-count-sort 1 "$repeated = (List.replicate (8192 : Int) (0 : Int))"

same='∀ (x0_s : List Int) (x0_p : Int) (x0_q : Int),\n  (h1 : x0_p = x0_q) →\n  '
claim congruence 0 "${same}(Makoto.Seq.get x0_s x0_p) = (Makoto.Seq.get x0_s x0_q)"
claim false-congruence 1 "${same}(Makoto.Seq.get x0_s x0_p) ≠ (Makoto.Seq.get x0_s x0_q)"
claim unrelated 1 "${same}x0_p = (1 : Int)"
order='∀ (x0_x : Int) (x0_y : Int),\n  (h1 : x0_x < x0_y) →\n  (h2 : x0_y ≤ (18446744073709551615 : Int)) →\n  '
claim upper 0 "${order}(x0_x + (1 : Int)) ≤ (18446744073709551615 : Int)"
claim strict-upper 1 "${order}(x0_x + (1 : Int)) < (18446744073709551615 : Int)"
claim cancel 0 "${order}((9 : Int) - x0_y) < ((9 : Int) - x0_x)"
claim false-cancel 1 "${order}((9 : Int) - x0_x) < ((9 : Int) - x0_y)"
claim conditional 0 "${order}x0_x = (if x0_x < x0_y then x0_x else x0_y)"
claim false-conditional 1 "${order}x0_x = (if x0_x < x0_y then x0_y else x0_x)"
claim partition 0 '∀ (x0_x : Int),\n  (x0_x < (2 : Int)) ∨ ((2 : Int) ≤ x0_x)'
claim gap 1 '∀ (x0_x : Int),\n  (x0_x < (2 : Int)) ∨ ((2 : Int) < x0_x)'

chain='∀ (x0_x : Int) (x0_y : Int) (x0_z : Int),\n  (h1 : x0_x ≤ x0_y) →\n  (h2 : x0_y ≤ x0_z) →\n  '
claim equal-cycle 0 "${chain}(x0_z ≤ x0_x) → (x0_x = x0_y)"
claim one-way 1 "${chain}(x0_x ≤ x0_z) → (x0_x = x0_y)"
claim inverse 0 '∀ (x0_x : Int),\n  ((x0_x + (1 : Int)) - (1 : Int)) = x0_x'
claim restore 0 '∀ (x0_x : Int) (x0_y : Int),\n  ((x0_x - x0_y) + x0_y) = x0_x'
claim restore-left 0 '∀ (x0_x : Int) (x0_y : Int),\n  (x0_y + (x0_x - x0_y)) = x0_x'
claim restore-wrong 1 '∀ (x0_x : Int) (x0_y : Int),\n  ((x0_x - x0_y) + x0_x) = x0_x'
claim restore-left-wrong 1 '∀ (x0_x : Int) (x0_y : Int),\n  (x0_y + (x0_y - x0_x)) = x0_x'
claim different-offset 1 '∀ (x0_x : Int),\n  ((x0_x + (2 : Int)) - (1 : Int)) = x0_x'
bounded='∀ (x0_x : Int),\n  (h1 : (0 : Int) ≤ x0_x) →\n  (h2 : x0_x ≤ (1844674407370955161 : Int)) →\n  '
claim fits 0 "${bounded}((x0_x * (10 : Int)) + (5 : Int)) ≤ (18446744073709551615 : Int)"
claim exceeds 1 "${bounded}((x0_x * (10 : Int)) + (6 : Int)) ≤ (18446744073709551615 : Int)"
claim negative-product 1 '∀ (x0_x : Int),\n  (h1 : x0_x < (0 : Int)) →\n  (0 : Int) ≤ (x0_x * (10 : Int))'
slice='(Makoto.V2.list_slice x0_s x0_lo x0_hi)'
binders='∀ (x0_s : List Int) (x0_lo : Int) (x0_hi : Int),\n  '
size="(Makoto.Seq.len $slice)"
nonempty="${binders}(h1 : (0 : Int) < $size) →\n  "
positive="${nonempty}(h2 : (0 : Int) ≤ x0_lo) →\n  "
first="(Makoto.Seq.get $slice (0 : Int))"
claim first-element 0 "${positive}$first = (Makoto.Seq.get x0_s x0_lo)"
claim last-instead 1 "${positive}$first = (Makoto.Seq.get x0_s x0_hi)"
claim negative-start 1 "${nonempty}$first = (Makoto.Seq.get x0_s x0_lo)"
claim empty-slice 1 "${binders}(h1 : (0 : Int) ≤ x0_lo) →\n  $first = (Makoto.Seq.get x0_s x0_lo)"
claim take-length 0 "${binders}(h1 : x0_lo ≤ x0_hi) →\n  (x0_lo + $size) ≤ x0_hi"
claim reversed-slice 1 "${binders}(x0_lo + $size) ≤ x0_hi"

# Check signs, masks, modulo and division without machine wraparound.
claim negative-literal 0 '(-9223372036854775808 : Int) < (0 : Int)'
claim negative-sign 1 '(-9 : Int) = (9 : Int)'
claim negative-zero 1 '(-0 : Int) = (0 : Int)'
number='∀ (x0 : Int),\n  '
claim mask 0 "${number}(Makoto.band (64 : Nat) false x0 (31 : Int)) ≤ (31 : Int)"
claim mask-strict 1 "${number}(Makoto.band (64 : Nat) false x0 (31 : Int)) < (31 : Int)"
claim negative-mask 1 "${number}(Makoto.band (64 : Nat) false x0 (-1 : Int)) ≤ (31 : Int)"
claim short-mask 0 "${number}(Makoto.band (32 : Nat) false x0 (1 : Int)) < (2 : Int)"
claim mask-alias 1 "${number}(h1 : x0 ≥ (4294967295 : Int)) →\n  (h2 : (Makoto.band (32 : Nat) false x0 x0) = x0) →\n  False"
claim mask-alias-right 1 "${number}(h1 : x0 ≥ (1 : Int)) →\n  (h2 : (Makoto.band (64 : Nat) false (1 : Int) x0) = x0) →\n  False"
claim or32 0 "${number}(Makoto.bor (32 : Nat) false x0 (1 : Int)) = (Makoto.bor (32 : Nat) false x0 (1 : Int))"
claim or-width 1 "${number}(Makoto.bor (32 : Nat) false x0 (1 : Int)) = (Makoto.bor (64 : Nat) false x0 (1 : Int))"
claim or-operator 1 "${number}(Makoto.bor (32 : Nat) false x0 (1 : Int)) = (Makoto.band (32 : Nat) false x0 (1 : Int))"
claim or-type 1 "${number}(Makoto.bor (32 : Nat) false true x0) = x0"
claim changed-width 1 "${number}(Makoto.band (32 : Nat) false x0 (-1 : Int)) = (Makoto.band (64 : Nat) false x0 (-1 : Int))"
claim mask-vs-xor 1 "${number}(Makoto.bxor (64 : Nat) false x0 (31 : Int)) ≤ (31 : Int)"
claim modulo 0 "${number}(x0 % (10 : Int)) < (10 : Int)"
claim modulo-limit 1 "${number}(x0 % (10 : Int)) < (9 : Int)"
claim modulo-zero 1 "${number}(x0 % (0 : Int)) < (10 : Int)"
quotient="${number}(h1 : (0 : Int) ≤ x0) →\n  (h2 : x0 < (64 : Int)) →\n  "
claim division 0 "${quotient}(x0 / (8 : Int)) < (8 : Int)"
claim division-limit 1 "${quotient}(x0 / (8 : Int)) < (7 : Int)"
claim division-sign 1 "${number}(0 : Int) ≤ (x0 / (8 : Int))"
claim division-vs-modulo 1 "${number}(x0 % (8 : Int)) = (x0 / (8 : Int))"
claim power-vs-argument 1 "${number}(Makoto.pow2 x0) = x0"
# Moving terms across inequalities requires identical operands.
gap='∀ (x0 : Int) (x1 : Int) (x2 : Int),\n  (h1 : x2 ≤ (x0 - x1)) →\n  '
claim move 0 "${gap}(x1 + x2) ≤ x0"
claim move-strict 1 "${gap}(x1 + x2) < x0"
claim move-changed 1 "${gap}(x1 + x1) ≤ x0"
claim move-negative 0 "${number}(h1 : (x0 - (1 : Int)) ≤ (-2 : Int)) →\n  x0 ≤ (-1 : Int)"
claim move-wrong 1 "${number}(h1 : (x0 - (1 : Int)) ≤ (-2 : Int)) →\n  x0 < (-1 : Int)"
claim decrease 0 "${number}(h1 : x0 > (0 : Int)) →\n  ((7 : Int) - x0) < (7 : Int)"
claim decrease-weak 1 "${number}(h1 : x0 ≥ (0 : Int)) →\n  ((7 : Int) - x0) < (7 : Int)"

# A clipped slice can be shorter than hi - lo.
ordered="${binders}(h1 : (0 : Int) ≤ x0_lo) →\n  (h2 : x0_lo ≤ x0_hi) →\n  (h3 : x0_hi = (x0_lo + (2 : Int))) →\n  "
full="${ordered}(h4 : x0_hi ≤ (Makoto.Seq.len x0_s)) →\n  "
claim exact-slice 0 "${full}$size = (2 : Int)"
claim clipped-slice 1 "${ordered}$size = (2 : Int)"
claim wrong-size 1 "${full}$size = (3 : Int)"
claim clipped-left 1 "${binders}(h1 : x0_lo ≤ x0_hi) →\n  (h2 : x0_hi ≤ (Makoto.Seq.len x0_s)) →\n  (h3 : x0_hi = (x0_lo + (2 : Int))) →\n  $size = (2 : Int)"
# Only the actual record fields are projected, with no capacity assumption.
vec="({ elems := $xs, cap := (5 : Int) } : Makoto.V2.Vec Int)"
claim literal-cap 0 "(Makoto.V2.cap $vec) = (5 : Int)"
claim literal-elements 0 "(Makoto.Seq.len ($vec.elems)) = (2 : Int)"
claim literal-length-vs-cap 1 "(Makoto.Seq.len ($vec.elems)) = (Makoto.V2.cap $vec)"
claim changed-elements 1 "(Makoto.Seq.get ($vec.elems) (1 : Int)) = (97 : Int)"
bytes=$(printf '%s' "$word_range" | sed 's/18446744073709551615/255/')
claim bytes-vs-words 1 "$word_premise$bytes"
claim bytes-fixed 0 "∀ (x0_s : List Int),\n  (h1 : $bytes) →\n  $bytes"
claim bytes-fixed-other-count 1 "∀ (x0_s : List Int),\n  (h1 : $bytes) →\n  $(printf '%s' "$bytes" | sed 's/8192/8193/')"
claim escaped-w0 1 '∀ (w0 : Int),\n  w0 = w0'
lists='∀ (w1 : List Int) (w2 : List Int),\n  '
splice='(Makoto.V2.list_splice w1 (1 : Int) (2 : Int) w2)'
claim splice 0 "${lists}$splice = $splice"
claim changed-splice 1 "${lists}$splice = (Makoto.V2.list_splice w1 (1 : Int) (3 : Int) w2)"
claim bad-concat 1 "${lists}(Makoto.Seq.concat w1 (1 : Int)) = w1"
claim concat-order 1 "${lists}(Makoto.Seq.concat w1 w2) = (Makoto.Seq.concat w2 w1)"
# Scaled differences and translated sums must use the same factors and
# reserve exactly the claimed offset. Weaker premises permit equality.
shift='∀ (x0_a : Int) (x0_j : Int) (x0_w : Int) (x0_n : Int),\n  (h1 : x0_a ≤ (x0_n - x0_w)) →\n  (h2 : (3 : Int) ≤ (x0_w - x0_j)) →\n  '
claim sum-gap 0 "${shift}((x0_a + x0_j) + (2 : Int)) < x0_n"
claim sum-gap-boundary 1 "${shift}((x0_a + x0_j) + (3 : Int)) < x0_n"
scale='∀ (x0_x : Int) (x0_y : Int),\n  (h1 : x0_x < x0_y) →\n  '
claim product-gap 0 "${scale}(((4 : Int) * x0_x) + (3 : Int)) < ((4 : Int) * x0_y)"
claim product-boundary 1 "${scale}(((4 : Int) * x0_x) + (4 : Int)) < ((4 : Int) * x0_y)"
claim product-factor 1 "${scale}(((4 : Int) * x0_x) + (3 : Int)) < ((3 : Int) * x0_y)"
claim product-negative 1 "${scale}(((0 : Int) - (4 : Int)) * x0_x) < (((0 : Int) - (4 : Int)) * x0_y)"
claim quotient-upper 0 '∀ (x0_d : Int),\n  (h1 : (0 : Int) < x0_d) →\n  ((9 : Int) / x0_d) ≤ (9 : Int)'
claim quotient-sign 1 '∀ (x0_d : Int),\n  (h1 : (0 : Int) < x0_d) →\n  (((0 : Int) - (9 : Int)) / x0_d) ≤ ((0 : Int) - (9 : Int))'

stride='∀ (x0_r : Int) (x0_n : Int) (x0_c : Int) (x0_m : Int),\n  (h1 : x0_r < x0_n) →\n  (h2 : x0_c < x0_m) →\n  (h3 : (0 : Int) ≤ x0_m) →\n  '
offset='((5 : Int) * ((x0_r * x0_m) + x0_c))'
limit='(((5 : Int) * x0_n) * x0_m)'
claim stride-bound 0 "${stride}($offset + (4 : Int)) < $limit"
claim stride-boundary 1 "${stride}($offset + (5 : Int)) < $limit"
claim stride-wrong-scale 1 "${stride}$offset < (((4 : Int) * x0_n) * x0_m)"
claim stride-negative 1 "∀ (x0_r : Int) (x0_n : Int) (x0_c : Int) (x0_m : Int),\n  (h1 : x0_r < x0_n) →\n  (h2 : x0_c < x0_m) →\n  $offset < $limit"
claim stride-last-column 1 "∀ (x0_r : Int) (x0_n : Int) (x0_c : Int) (x0_m : Int),\n  (h1 : x0_r < x0_n) →\n  (h2 : x0_c ≤ x0_m) →\n  (h3 : (0 : Int) ≤ x0_m) →\n  $offset < $limit"

# Every possible index needs a bound. Appending or writing a larger value
# invalidates the smaller ceiling, including on a variable read index.
cells='∀ (x0_xs : List Int) (x0_i : Int),\n  (h1 : (Makoto.Seq.len x0_xs) = (2 : Int)) →\n  (h2 : (Makoto.Seq.get x0_xs (0 : Int)) ≤ (5 : Int)) →\n  '
covered="${cells}(h3 : (Makoto.Seq.get x0_xs (1 : Int)) ≤ (6 : Int)) →\n  "
claim cell-upper 0 "${covered}(Makoto.Seq.get x0_xs x0_i) ≤ (6 : Int)"
claim cell-missing 1 "${cells}(Makoto.Seq.get x0_xs x0_i) ≤ (6 : Int)"
claim cell-upper-wrong 1 "${covered}(Makoto.Seq.get x0_xs x0_i) ≤ (5 : Int)"
claim cell-write 0 "${covered}(Makoto.Seq.get (Makoto.Seq.update x0_xs x0_i (6 : Int)) x0_i) ≤ (6 : Int)"
claim cell-write-too-large 1 "${covered}(Makoto.Seq.get (Makoto.Seq.update x0_xs x0_i (7 : Int)) x0_i) ≤ (6 : Int)"
claim cell-replicate 0 '∀ (x0_i : Int),\n  (Makoto.Seq.get (List.replicate (5 : Nat) (2 : Int)) x0_i) ≤ (2 : Int)'
claim cell-replicate-wrong 1 '∀ (x0_i : Int),\n  (Makoto.Seq.get (List.replicate (5 : Nat) (3 : Int)) x0_i) ≤ (2 : Int)'
items='∀ (x0_a : Int) (x0_b : Int) (x0_i : Int),\n  (h1 : x0_a ≤ (2 : Int)) →\n  (h2 : x0_b ≤ (3 : Int)) →\n  '
claim cell-items 0 "${items}(Makoto.Seq.get ([x0_a, x0_b] : List Int) x0_i) ≤ (3 : Int)"
claim cell-item-bound 1 "${items}(Makoto.Seq.get ([x0_a, x0_b] : List Int) x0_i) ≤ (2 : Int)"
claim cell-item-free 1 "${items}(Makoto.Seq.get ([x0_a, x0_z] : List Int) x0_i) ≤ (3 : Int)"

# A symbolic array and a concrete literal of the same length produce
# the same length graph. A change of length must change the graph.
digits='∀ (x0_a : Int) (x0_b : Int),\n  '
printf '%b' "${digits}(Makoto.Seq.len ([(1 : Int), (2 : Int)] : List Int)) = (2 : Int)" > "$tmp/reference"
printf '%b' "${digits}(Makoto.Seq.len ([x0_a, x0_b] : List Int)) = (2 : Int)" > "$tmp/input"
expect symbolic-array-length 0 "$tmp/reference"
printf '%b' "${digits}(Makoto.Seq.len ([x0_a] : List Int)) = (2 : Int)" > "$tmp/input"
expect symbolic-array-short 1 "$tmp/reference"
printf '%b' "${digits}(Makoto.Seq.len ([x0_a, x0_z] : List Int)) = (2 : Int)" > "$tmp/input"
expect symbolic-array-unbound 1 "$tmp/reference"

# The difference fixes the offset including the literal's sign.
claim difference-offset 0 '∀ (x0_x : Int) (x0_y : Int),\n  (h1 : (x0_x - x0_y) = (2 : Int)) →\n  (x0_y + (1 : Int)) < x0_x'
claim difference-boundary 1 '∀ (x0_x : Int) (x0_y : Int),\n  (h1 : (x0_x - x0_y) = (2 : Int)) →\n  (x0_y + (2 : Int)) < x0_x'
claim difference-sign 0 '∀ (x0_x : Int) (x0_y : Int),\n  (h1 : (x0_x - x0_y) = ((0 : Int) - (2 : Int))) →\n  (x0_x + (1 : Int)) < x0_y'
claim difference-reversal 1 '∀ (x0_x : Int) (x0_y : Int),\n  (h1 : (x0_x - x0_y) = ((0 : Int) - (2 : Int))) →\n  x0_y < x0_x'
claim difference-missing 1 '∀ (x0_x : Int) (x0_y : Int),\n  (h1 : (x0_x - x0_y) ≤ (2 : Int)) →\n  (x0_y + (1 : Int)) < x0_x'

# Fixed independent tagged SHA-256 values for two synthetic one-goal
# records. Rebinding the false claim to its own correct ids must still fail.
defs=sha256:6ad32853a39239ba8faed87316232c3af2752e61b3981298d8bea8812167148f
prelude=sha256:e34334bf6cb7d4c13ab776306208f1026b99f853817a715413b9595721a603cf
build=sha256:aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
id='test::check#s0.assert.1'
prepare() {
    printf 'import Makoto.Prelude\nimport Makoto.Proof.Termination\n\nnamespace MakotoPkg\nnoncomputable section\n\nend\nend MakotoPkg\n\000%s\000' "$id" > "$tmp/input"
    printf '∀ (x0_x : Int),\n  (h1 : (0 : Int) ≤ x0_x) →\n  (0 : Int) < (x0_x %s (1 : Int))\000' "$1" >> "$tmp/input"
    printf '{"base":"%s","definitions":"%s","obligations":[{"goal":"%s","id":"%s"}],"toolchain":{"build":"%s","kernel":{"build":"%s","name":"makoto-linear","version":"4"},"makoto":"0.2.0","portfolio":"linear-elimination/4","prelude":"%s","saniwa_profile":"makoto-linear/4","ukehi_rules":2}}' \
        "$base" "$defs" "$goal" "$id" "$build" "$build" "$prelude" > "$tmp/meta"
    printf '{"base":"%s","goal":"%s","id":"%s","profile":"makoto-linear/4","translation":"focused","weights":[[1],[0,2]]}' \
        "$base" "$goal" "$id" > "$tmp/cert"
}
base=sha256:98e3d1bc4a222e7999180a68d6b1deec4a60f34b83fd9c5040a7fa68300a7315
goal=sha256:9b6922689f8166160e8a02408e3776854de99bd4f871fa534ed92fcefe224b3a
prepare +
expect bound 0 "$tmp/meta" "$tmp/cert"
sed 's/\[0,2\]/[0,0]/' "$tmp/cert" > "$tmp/changed"
expect zero-branch 1 "$tmp/meta" "$tmp/changed"
for change in 's/98e3/98f3/' 's/6ad3/6ad4/' 's/e343/e344/' 's/ukehi_rules":2/ukehi_rules":3/' 's/aaaaaa/baaaaa/g'
do
    sed "$change" "$tmp/meta" > "$tmp/changed"
    expect altered-field 1 "$tmp/changed" "$tmp/cert"
done
prepare -
expect altered-statement 1 "$tmp/meta" "$tmp/cert"
base=sha256:62e2f3fdd72c2aef84d43b962793ff562925f3d22629f7efd112a2005be4ac5b
goal=sha256:4769bbe6d8209d85b97b5aebe9ae4c4e207c56119df74a12a417a4647f815588
prepare -
expect rebound-false-claim 1 "$tmp/meta" "$tmp/cert"
echo 'Statement binding and independent claim checks passed'
