#!/bin/sh
# Recheck a released arithmetic class proof and every signed matrix
# cell without taking a matrix or an observer as input.
set -eu
seed=${1:?expected bootstrap compiler}
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
fixtures=$here/maintainer/class-matrices
kernel=$here/../crates/kamotsu/src/native_proof/kernel.mkt
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-class-matrices.XXXXXXXX")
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
[ "$(sha "$statement")" = 5648d2b4c1ff5e6766e854f5488da522f2e0254ee02312757b8dbc5bcd708587 ]
[ "$(sha "$cert")" = 24f3f34f10d183c2d2d5756d45e5d9b07067fb35c5fbdc6016d920649e3ca9b6 ]

order_statement=$fixtures/order-statement
order_cert=$fixtures/order-certificate
[ "$(sha "$order_statement")" = 5af449850cafb34a38582a08a8376a22d66111676737eeff33735e0b998787f6 ]
[ "$(sha "$order_cert")" = 1a0e333b99510266b1c11738c1e81e5d100e4cbfe340d6e3d0cddaa833655082 ]

# Expose the private entry points in this disposable test module only.
set -- receipts intro focused observed projection selection countdown focus component ranges lower branches binding claim logic reduce statement variant witness bundle digest files
for name do
    cp "$here/tools/$name.mkt" "$work/"
    if [ -f "$here/tools/$name.spec.mkt" ]; then cp "$here/tools/$name.spec.mkt" "$work/"; fi
done
sed 's/^fn receipt_kind(/pub fn receipt_kind(/' "$here/tools/receipts.mkt" > "$work/receipts.mkt"
sed 's/^fn class_source(/pub fn class_source(/' "$here/tools/focus.mkt" > "$work/focus.mkt"
[ "$(tail -n 1 "$kernel")" = 'fn main() {}' ]
for module in branches focus; do sed '$d' "$kernel" >> "$work/$module.mkt"; done
for module do printf 'mod %s;\n' "$module"; done > "$work/main.mkt"
cat >> "$work/main.mkt" <<'MKT'
use receipts::receipt_kind;
use focus::class_source;
use claim::matches_statement;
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
    if bytes_equal(&mode, b"order") {
        return inspect(&s, &evidence, &mode, &base, b"sha256:1e66b3e545f4ff43f4fdfd0b668b1d3247d98d180dfd433188ef75f150ac5688", b"number::number_half#s50.invariant_preserved.1", true);
    }
    return inspect(&s, &evidence, &mode, &base, b"sha256:4ddb6e1f0aa7e27f081c7e623547d0da009c40dece709016437512a5a847693a", b"symbols::type_code_in#s454.postcondition.4", false);
}
fn inspect(s: &[u8], evidence: &[u8], mode: &[u8], base: &[u8], goal: &[u8], id: &[u8], order_case: bool) -> u8 uses io, alloc {
    // Only the inner controls change the statement without rebinding its digest.
    if !bytes_equal(&mode, b"inner") && !matches_statement(&s, &goal) { return 2; }
    let mut level: usize = 10;
    if bytes_equal(&mode, b"original") { level = 9; }
    let kind = receipt_kind(&s, &evidence, &base, &goal, &id, level);
    if bytes_equal(&mode, b"matrix") || order_case {
        if kind != 19 { return 1; }
        let mut dims: [u64; 3] = [0; 3];
        let mut cells: [u64; 65535] = [0; 65535];
        if !class_source(&s, &mut cells, &mut dims) { return 1; }
        if order_case {
            if dims[0] != 57 || dims[1] != 33 || dims[2] != 0 { return 1; }
        } else if dims[0] != 103 || dims[1] != 110 || dims[2] != 1 { return 1; }
        let end = dims[0] as usize * dims[1] as usize * 3;
        print_uint(dims[1]);
        let mut i: usize = 0;
        while i < end
            decreases end - i
        {
            print_str(",");
            print_uint(cells[i]);
            i += 1;
        }
        print_str("\n");
    } else { print_uint(kind as u64); }
    0
}
MKT
sh "$here/input.sh" "$work" "$@" > "$work/input"
"$seed" < "$work/input" > "$work/probe.c"
"${CC:-cc}" -std=c11 -O2 -Werror=return-type "$work/probe.c" -o "$work/probe"
probe=$work/probe
"$probe" "$statement" "$cert" matrix > "$work/matrix"
[ "$(sha "$work/matrix")" = ff7049cd790d69a4ce20ecfa2c7fb66f0fff3f84a609858e31f8f80bca6f6788 ]
"$probe" "$order_statement" "$order_cert" order > "$work/order"
[ "$(sha "$work/order")" = e8da7af7daebda3d6e22a0a800ce991af8e2465ee9441ce21e3abce886d7ddc2 ]
[ "$("$probe" "$statement" "$cert" original)" = 1 ]
[ "$("$probe" "$statement" "$cert" expanded)" = 19 ]

prefix=$(sed 's/\[\[.*$//' "$cert")
second=$(sed 's/^.*\],\[//;s/\]\]}$//' "$cert")
evidence() {
    printf '%s' "$1" > "$work/changed"
    actual=$("$probe" "$statement" "$work/changed" expanded)
    if [ "$actual" != "$2" ]; then
        echo "Unexpected class result $actual for $3" >&2
        exit 1
    fi
}
# Rescaling a branch preserves its contradiction. An all-zero prefix
# or changing just one coefficient of the 103-row branch must fail.
twice=$(printf '%s' "$second" | tr '1' '2')
evidence "${prefix}[[2],[$twice]]}" 19 rescale
i=1
while [ "$i" -le 103 ]; do
    changed=$(printf '%s' "$second" | awk -F, -v i="$i" 'BEGIN{OFS=","} {$i=$i+1; print}')
    evidence "${prefix}[[1],[$changed]]}" 0 "weight $i"
    i=$((i+1))
done
for weights in "[[$second]]" "[[$second],[1]]" "[[1],[$second,0]]" \
    "[[1],[$second],[1]]" "[[1]]" "[[1,0],[$second]]" "[[0],[$second]]" \
    "[[-1],[$second]]" "[[9223372036854775808],[$second]]"; do
    evidence "$prefix$weights}" 0 'weights or branch shape'
done
for edit in 's/sha256:e8/sha256:e7/' 's/sha256:4d/sha256:4c/' 's/s454/s455/' \
    's/linear\/4/linear\/3/' 's/"profile"/"prepared":false,"profile"/' \
    's/"arithmetic_classes"/"arithmetic_class"/' 's/}$//'; do
    evidence "$(sed "$edit" "$cert")" 0 "$edit"
done
evidence "$(sed 's/"profile"/"prepared":true,"profile"/' "$cert")" 1 prepared
printf '%s' "$(sed 's/90 : Int/89 : Int/g' "$statement")" > "$work/changed"
if cmp -s "$work/changed" "$statement"; then exit 1; fi
if "$probe" "$work/changed" "$cert" expanded; then exit 1; fi
# A small unsplit matrix with addition. A stricter conclusion is false
# at x0_u = 2 and x0_v = 3. A different gate cannot stand in for a premise.
printf '%s' "${prefix}[[1,1,1,1,0]]}" > "$work/weights"
miniature() {
    printf '%s' "$1" > "$work/goal"
    actual=$("$probe" "$work/goal" "$work/weights" inner)
    if [ "$actual" != "$2" ]; then
        echo "Unexpected class replay result $actual for $1" >&2
        exit 1
    fi
}
mini='∀ (x0_u : Int) (x0_v : Int) (x0_w : Int),
  (h1 : x0_u ≤ (2 : Int)) →
  (h2 : x0_v ≤ (3 : Int)) →
  (h3 : x0_w = (x0_u + x0_v)) →
  x0_w < (6 : Int)'
miniature "$mini" 19
miniature "$(printf '%s' "$mini" | sed 's/6 : Int/5 : Int/')" 0
miniature "$(printf '%s' "$mini" | sed 's/x0_u + x0_v/x0_v + x0_v/')" 0
miniature "$(printf '%s' "$mini" | sed 's/x0_v ≤/x0_u ≤/')" 0
miniature 'False' 1
echo 'Arithmetic class replay passed, including the forced split, all 103 weight mutations, the order closure and false source controls.'
