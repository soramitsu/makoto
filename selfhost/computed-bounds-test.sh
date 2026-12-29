#!/bin/sh
# Pinned S0 statements and certificates from the library kit. Check each
# transition and require the earlier profile to remain decode-only.
# Add --computed to include the two level 32 receipts and all their rows.
set -eu
seed=${1:?expected bootstrap compiler}
computed=0
case ${2:-} in
    '') ;;
    --computed) computed=1 ;;
    *) echo "usage: $0 SEED [--computed]" >&2; exit 2 ;;
esac
[ "$#" -le 2 ] || exit 2
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
fixtures=$here/maintainer/computed-bounds
kernel=$here/../crates/kamotsu/src/native_proof/kernel.mkt
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-computed-bounds.XXXXXXXX")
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

# Expose the receipt dispatcher only in this disposable test package.
set -- receipts intro focused observed projection selection countdown focus component ranges lower branches binding claim logic reduce statement variant witness bundle digest files
for name do
    cp "$here/tools/$name.mkt" "$here/tools/$name.spec.mkt" "$work/"
done
sed 's/^fn receipt_kind(/pub fn receipt_kind(/' "$here/tools/receipts.mkt" > "$work/receipts.mkt"
[ "$(tail -n 1 "$kernel")" = 'fn main() {}' ]
for name in branches focus; do sed '$d' "$kernel" >> "$work/$name.mkt"; done
for name do printf 'mod %s;\n' "$name"; done > "$work/main.mkt"
cat >> "$work/main.mkt" <<'MKT'
use files::argument;
use files::read_file;
use files::bytes_equal;
use statement::statement_tree;
use claim::matches_statement;
use receipts::receipt_kind;
fn main() -> u8 uses io, fs, alloc, env {
    let mut path: Vec<u8> = vec_new();
    let mut file: Vec<u8> = vec_new();
    let mut mode: Vec<u8> = vec_new();
    let mut s: Vec<u8> = vec_new();
    let mut evidence: Vec<u8> = vec_new();
    let mut base: Vec<u8> = vec_new();
    let mut goal: Vec<u8> = vec_new();
    let mut id: Vec<u8> = vec_new();
    if !argument(1, &mut path) || !argument(2, &mut file) || !argument(3, &mut mode)
        || !argument(4, &mut base) || !argument(5, &mut goal) || !argument(6, &mut id) { return 2; }
    if !read_file(&path, &mut s) || !read_file(&file, &mut evidence) { return 2; }
    // Only a formula mutation may bypass the outer goal digest. Its
    // syntax and the proof itself are still checked against the new goal.
    if bytes_equal(&mode, b"inner") {
        let mut a: [u64; 65535] = [0; 65535];
        if statement_tree(&s, &mut a) == 0 { return 3; }
    } else if !matches_statement(&s, &goal) { return 2; }
    let mut family: Vec<u8> = vec_new();
    if !argument(7, &mut family) { return 2; }
    let mut level: usize = 0;
    if bytes_equal(&family, b"slice") { level = 27; }
    if bytes_equal(&family, b"affine") { level = 30; }
    if bytes_equal(&family, b"computed") { level = 32; }
    if level == 0 { return 2; }
    if bytes_equal(&mode, b"old") { level -= 1; }
    let kind = receipt_kind(&s, &evidence, &base, &goal, &id, level);
MKT
if [ "$computed" = 1 ]; then
    cat >> "$work/main.mkt" <<'MKT'
    if bytes_equal(&mode, b"matrix") {
        let mut graph: Vec<u8> = vec_new();
        if kind != 13 || !focused::computed_graph(&s, &mut graph) { return 4; }
        if !branches::matrices(&graph) { return 4; }
        return 0;
    }
MKT
fi
cat >> "$work/main.mkt" <<'MKT'
    print_uint(kind as u64);
    return 0;
}
MKT
sh "$here/input.sh" "$work" "$@" > "$work/input"
"$seed" < "$work/input" > "$work/probe.c"
"${CC:-cc}" -std=c11 -O2 -Werror=return-type "$work/probe.c" -o "$work/probe"

base=sha256:bf50351064bc240cdf2342d3a01e3be1f5174679f2ff25dc63c1a701bc44b9cb

probe() {
    "$work/probe" "$1" "$2" "$3" "$base" "$goal" "$id" "$family"
}

# The caller supplies the exact expected outcome. A rejected witness
# returns zero. An unsupported rule is one, which proves nothing.
check() {
    got=$(probe "$1" "$2" "$3")
    if [ "$got" != "$4" ]; then
        echo "$id $3 $5 returned $got, expected $4" >&2
        exit 1
    fi
}

invalid() {
    printf '%s' "$(sed "$1" "$cert")" > "$work/modified"
    if cmp -s "$cert" "$work/modified"; then echo "Unchanged certificate $1" >&2; exit 1; fi
    check "$statement" "$work/modified" current 0 "$1"
}

# Reject a changed goal with its original pin. Then test the proof
# separately on the modified, still parseable formula.
formula() {
    printf '%s' "$(sed "$2" "$statement")" > "$work/changed"
    if cmp -s "$statement" "$work/changed"; then echo "Unchanged goal $2" >&2; exit 1; fi
    rc=0
    probe "$work/changed" "$cert" current > "$work/out" || rc=$?
    [ "$rc" = 2 ] && [ ! -s "$work/out" ] || exit 1
    check "$work/changed" "$cert" inner "$1" "$2"
}

fixture() {
    family=$1
    id=$3
    cert=$fixtures/$2.certificate
    statement=$fixtures/$2.statement
    case $2 in
        digest-*)
            # The three S0 statements share their first 92 hypotheses.
            statement=$work/statement
            {
                sed -n '1p' "$fixtures/$2.parts"
                cat "$fixtures/digest.hypotheses"
                printf '%s' "$(sed '1d' "$fixtures/$2.parts")"
            } > "$statement"
            ;;
    esac
    [ "$(sha "$statement")" = "$4" ]
    [ "$(sha "$cert")" = "$5" ]
    goal=$(sed -n 's/.*"goal":"\(sha256:[a-f0-9]*\)".*/\1/p' "$cert")
    check "$statement" "$cert" old 1 original
    check "$statement" "$cert" current "$6" original
    invalid 's/"base":"sha256:./"base":"sha256:0/'
    invalid 's/"goal":"sha256:./"goal":"sha256:f/'
    invalid 's/#s/#s1/'
    invalid 's|linear/4|linear/3|'
    invalid 's/\[\[./[[-1/'
    invalid 's/\]\]}$/,0]]}/'
    invalid 's/\]\]}$/],[1]]}/'
}

slice_checks() {
    bound=$1
    hi=$2
    lo=$3
    upper=$4
    lower=$5
    order=$6
    invalid 's/"prepared":true/"prepared":false/'
    invalid 's/\[\[1\]\]/[[0]]/'
    formula 1 '$s/= (64 : Int)/= (63 : Int)/'
    formula 1 '$s/= (64 : Int)/= (-64 : Int)/'
    formula 1 '$s/x4_tail/x1_tail/'
    # The list, the final endpoint and the bound must belong together.
    formula 1 "/^  (h$bound :/d"
    formula 1 "/^  (h$bound :/s/x4_tail/x1_tail/"
    formula 1 "/^  (h$bound :/s/$hi/$lo/"
    formula 1 "/^  (h$bound :/s/: \(.*\)) →$/: False → (\1)) →/"
    formula 1 "/^  (h$bound :/s/: \(.*\)) →$/: (t28_0 = true) → (\1)) →/"
    formula 1 "/^  (h$upper :/s/: \(.*\)) →$/: (t28_0 = true) → (\1)) →/"
    formula 1 "/^  (h$lower :/s/: \(.*\)) →$/: True) →/"
    # Reversal cannot be hidden by an unsigned subtraction.
    formula 1 "/list_slice/s/$lo $hi/$hi $lo/"
    # The direct endpoint equations already establish their order.
    formula 15 "/^  (h$order :/s/: \(.*\)) →$/: True) →/"
}

fixture slice digest-67 'digest::sha256#s67.precondition.1' \
    13f2ef8030e2e0f42976e4503238976eb9f6ced41ff846b8d2eeee0c60811023 \
    b7253b7b4b764a95a645d9735b6f2e2f76b86987aad03f66086244de383f1362 15
slice_checks 99 t40_0 t39_0 96 94 98
formula 1 '/^  (h94 :/s/(0 : Int)/(-1 : Int)/'
formula 1 '/^  (h96 :/s/(64 : Int)/(-64 : Int)/'
formula 1 '/^  (h94 :/s/(0 : Int)/(-64 : Int)/; /^  (h96 :/s/(64 : Int)/(0 : Int)/'

fixture slice digest-71 'digest::sha256#s71.precondition.1' \
    d4ec614d442356cc43e5d6ae33da069d90019e4c70e4a0bd7c081f3800b21f9d \
    2b18abb34435ae86e9929adead9c55018e271b2aaf37814a28162c60824eee2f 15
slice_checks 110 t43_0 t42_0 107 105 109
formula 1 '/^  (h105 :/s/(64 : Int)/(-64 : Int)/'
formula 1 '/^  (h107 :/s/(128 : Int)/(-128 : Int)/'
formula 1 '$s/t42_0/t39_0/'
formula 1 '$s/t43_0/t40_0/'

fixture affine literal 'emit::emit_literal#s28.invariant_preserved.1' \
    5e87939a5defdbd5ecd6b2e5da79045399662adc8f07263c4c78dc2fb20f3485 \
    9f62e6b831a6e4c4cb028d50c700c1271ee7e635be47fe1688a9625d84eea474 5
invalid 's/\[\[1\]\]/[[0]]/'
formula 0 '$s/x3_run ≤ x2_i/x3_run < x2_i/'
formula 0 '$s/x2_i < x0_stop/x2_i > x0_stop/'
formula 0 '$s/x2_i < x0_stop/x2_i < x1_i/'
formula 0 '/^  (h67 :/s/= false/= true/'
formula 0 '/^  (h48 :/s/x1_run ≤ x1_i/x1_run ≥ x1_i/'
formula 0 '/^  (h127 :/s/x3_run = x2_run/x3_run = x0_stop/'
formula 0 '/^  (h129 :/s/x2_i = x0_next/True/'
formula 0 '/^  (h129 :/s/x2_i = x0_next/False → (x2_i = x0_next)/'
formula 5 '$s/x2_i < x0_stop/x2_i ≤ x0_stop/'
printf '%s\n' 'Replayed both focused slices and the ordered affine receipt.'

# Retain every branch and coefficient position. Replacing a single
# vector by zeros must invalidate its own branch even after a long prefix.
branches() {
    probe "$statement" "$cert" matrix > "$work/matrices"
    [ "$(wc -l < "$work/matrices")" -eq "$1" ]
    [ "$(sha "$work/matrices")" = "$2" ]
    invalid 's/,\[[0-9,]*\]\]}$/]}/'
    b=1
    while [ "$b" -le "$1" ]; do
        awk -v b="$b" -v count="$1" '
            {
                key = "\"weights\":[["
                p = index($0, key)
                if (!p) exit 1
                start = p + length(key)
                if (split(substr($0, start), rows, /\],\[/) != count) exit 1
                gsub(/[0-9]+/, "0", rows[b])
                printf "%s%s", substr($0, 1, start-1), rows[1]
                for (i = 2; i <= count; i++) printf "],[%s", rows[i]
            }
        ' "$cert" > "$work/modified"
        if cmp -s "$cert" "$work/modified"; then exit 1; fi
        check "$statement" "$work/modified" current 0 "zeroed branch $b"
        b=$((b+1))
    done
}

if [ "$computed" = 1 ]; then
    # SHA-256 pins cover all cells, in traversal order, of the signed
    # branch matrices exported by the independent S0 observer.
    fixture computed number 'number::number_half#s63.bounds.1' \
        19418394c0bdbf5583cc00a327a7595de93fbab93ef7ed8a96c6403676b794e2 \
        7ff481afb5ab61e97756c0b738836d5c2a9782ae0ac60799c3b9777f7f705813 13
    formula 0 '$s/x3_i </x3_i >/'
    formula 0 '/^  (h103 :/s/= false/= true/'
    formula 0 '/^  (h110 :/s/x3_i = x2_i/x3_i = cr34/'
    formula 0 '/^  (h85 :/s/w0 < (4 : Int)/w0 < (3 : Int)/'
    formula 13 '/^  (h85 :/s/(18446744073709551615 : Int)/(255 : Int)/'
    formula 0 '/^  (h84 :/s/(0 : Int)/(256 : Int)/; /^  (h85 :/s/(18446744073709551615 : Int)/(255 : Int)/'
    branches 40 b1f509b789248552d93bc75b66d48bc64d706d8bbe548bef1e2efaee27eb1e27

    # Keep the authenticated envelope shape. The inner mode omits the
    # statement hash so the same probe can exercise small synthetic goals.
    miniature() {
        printf '%s' "$1" > "$work/mini.statement"
        printf '%s%s}' "$(sed 's/\[\[.*$//' "$cert")" "$2" > "$work/mini.cert"
        check "$work/mini.statement" "$work/mini.cert" inner "$3" "$4"
    }

    repeated='∀ (x0_s : List Int) (x0_r : Int),
  (h1 : x0_s = (List.replicate (3 : Nat) (7 : Int))) →
  (h2 : x0_r ≤ (Makoto.Seq.get x0_s (3 : Int))) →
  x0_r < (1 : Int)'
    miniature "$repeated" '[[1,0,1]]' 13 repeated-default
    miniature "$(printf '%s' "$repeated" | sed 's/(3 : Nat)/(4 : Nat)/')" '[[1,0,1]]' 0 repeated-hit
    literal='∀ (x0_r : Int),
  (h1 : x0_r ≤ (Makoto.Seq.get ([(3 : Int), (300 : Int)] : List Int) (1 : Int))) →
  x0_r < (301 : Int)'
    miniature "$literal" '[[1,1]]' 13 integer-literal
    miniature "$(printf '%s' "$literal" | sed 's/(301 : Int)/(300 : Int)/')" '[[1,1]]' 0 integer-bound
    miniature "$(printf '%s' "$literal" | sed 's/(1 : Int)/(2 : Int)/;s/(301 : Int)/(1 : Int)/')" '[[1,1]]' 13 integer-default

    written='∀ (x0_xs : List Int) (x1_xs : List Int) (x0_i : Int) (x0_r : Int),
  (h1 : (0 : Int) ≤ x0_i) →
  (h2 : x0_i < (Makoto.Seq.len x0_xs)) →
  (h3 : x1_xs = (Makoto.Seq.update x0_xs x0_i (2 : Int))) →
  (h4 : (Makoto.Seq.get x1_xs x0_i) = x0_r) →
  (1 : Int) ≤ x0_r'
    alias_row='[[1,0,0,0,0,0,0,1]]'
    miniature "$written" "$alias_row" 13 alias
    miniature "$(printf '%s' "$written" | sed 's/(2 : Int)/(0 : Int)/')" "$alias_row" 0 alias-value
    miniature "$(printf '%s' "$written" | sed 's/h2 : x0_i </h2 : x0_i ≤/')" "$alias_row" 0 alias-upper
    miniature "$(printf '%s' "$written" | sed 's/h1 : (0 : Int) ≤ x0_i/h1 : x0_i ≤ (0 : Int)/')" "$alias_row" 0 alias-lower
    miniature "$(printf '%s' "$written" | sed '/(h3 :/s/h3 : \(.*\)) →/h3 : False → (\1)) →/')" "$alias_row" 0 alias-guarded

    fixture computed digest-56 'digest::sha256#s56.bounds.1' \
        16d21817d73c5e5c8936967ccaa9503dfa355c83be05fce706654ec820b18f1c \
        66860ccaa27651efcbcf0aac23916e6b52d2077038eb5e8d699ab43d67a800f4 13
    formula 0 '$s/t30_0 </t30_0 >/'
    formula 0 '$s/x4_tail/x0_data/'
    formula 0 '/^  (h78 :/s/(128 : Int)/(129 : Int)/'
    formula 0 '/^  (h80 :/s/x2_end = x1_end/x2_end = x0_bits/'
    formula 0 '/^  (h44 :/s/Seq.update x7_out/Seq.update x6_out/'
    formula 0 '/^  (h96 :/s/t29_0 - x4_i/t29_0 + x4_i/'
    branches 82 b8f39b43c6a357c8536470b7493b665ef9be16f79b8f721edead0f280b89b865
    printf '%s\n' 'Replayed both computed receipts and checked all 122 signed matrices.'
fi
