#!/bin/sh
# Replay two prepared contextual obligations from the library-kit release. The pinned matrix hashes are
# the independent selector's signed cells in branches::matrices order.
set -eu
seed=${1:?expected bootstrap compiler}
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
fixtures=$here/maintainer/context-slices
kernel=$here/../crates/kamotsu/src/native_proof/kernel.mkt
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-context-slices.XXXXXXXX")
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

# Expose receipt_kind only in this disposable test package.
set -- receipts intro focused observed projection selection countdown focus component ranges lower branches binding claim logic reduce statement variant witness bundle digest files
for name do
    cp "$here/tools/$name.mkt" "$work/"
    if [ -f "$here/tools/$name.spec.mkt" ]; then cp "$here/tools/$name.spec.mkt" "$work/"; fi
    printf 'mod %s;\n' "$name" >> "$work/main.mkt"
done
sed 's/^fn receipt_kind(/pub fn receipt_kind(/' "$here/tools/receipts.mkt" > "$work/receipts.mkt"
[ "$(tail -n 1 "$kernel")" = 'fn main() {}' ]
for module in branches focus; do sed '$d' "$kernel" >> "$work/$module.mkt"; done
cat >> "$work/main.mkt" <<'MKT'
use receipts::receipt_kind;
use focused::prepared_context_graph;
use claim::matches_statement;
use branches::matrices;
use files::argument;
use files::read_file;
use files::bytes_equal;
use variant::contextual_weights;
use focus::replay_matrices;

// Each archived weight is a single digit, zero or one. Exercise the
// arithmetic checker for every coefficient in every derived branch.
fn changes(graph: &[u8], evidence: &[u8], start: usize) -> usize {
    if evidence.len() > 1024 || start >= evidence.len() { return 0; }
    let mut copy: [u8; 1024] = [0; 1024];
    let mut i: usize = 0;
    while i < evidence.len()
        decreases evidence.len() - i
    {
        copy[i] = evidence[i];
        i += 1;
    }
    let mut count: usize = 0;
    let mut pos = start;
    while pos < evidence.len()
        decreases evidence.len() - pos
    {
        let digit = evidence[pos];
        if digit == 48 || digit == 49 {
            copy[pos] = 49;
            if digit == 49 { copy[pos] = 50; }
            if replay_matrices(&graph, &copy[0..evidence.len()], start, false) { return 0; }
            copy[pos] = digit;
            count += 1;
        }
        pos += 1;
    }
    return count;
}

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
    if !bytes_equal(&mode, b"inner") && !matches_statement(&s, &goal) { return 2; }
    let mut level: usize = 29;
    if bytes_equal(&mode, b"old") { level = 23; }
    if bytes_equal(&mode, b"prior") { level = 28; }
    let kind = receipt_kind(&s, &evidence, &base, &goal, &id, level);
    if bytes_equal(&mode, b"controls") {
        let mut data: Vec<u8> = vec_new();
        if kind != 14 || !prepared_context_graph(&s, &mut data) { return 1; }
        let start = contextual_weights(&evidence, &base, &goal, &id, true);
        print_uint(changes(&data, &evidence, start) as u64);
    } else if bytes_equal(&mode, b"matrix") {
        let mut graph: Vec<u8> = vec_new();
        if kind != 14 || !prepared_context_graph(&s, &mut graph) || !matrices(&graph) { return 1; }
    } else { print_uint(kind as u64); }
    return 0;
}
MKT
sh "$here/input.sh" "$work" "$@" > "$work/input"
"$seed" < "$work/input" > "$work/probe.c"
"${CC:-cc}" -std=c11 -O1 -Werror=return-type "$work/probe.c" -o "$work/probe"
base=sha256:bf50351064bc240cdf2342d3a01e3be1f5174679f2ff25dc63c1a701bc44b9cb
check() {
    "$work/probe" "$1" "$2" "$3" "$base" "$goal" "$id"
}
reject() {
    [ "$(check "$statement" "$work/changed" new)" = 0 ] || {
        echo "Unexpected acceptance for $id ($1)" >&2
        exit 1
    }
}

while read -r fixture id goal source_hash cert_hash branches rows matrix; do
    statement=$fixtures/$fixture.statement
    certificate=$fixtures/$fixture.certificate
    [ "$(sha "$statement")" = "$source_hash" ]
    [ "$(sha "$certificate")" = "$cert_hash" ]
    [ "$(check "$statement" "$certificate" old)" = 1 ]
    [ "$(check "$statement" "$certificate" prior)" = 1 ]
    [ "$(check "$statement" "$certificate" new)" = 14 ]
    check "$statement" "$certificate" matrix > "$work/cells"
    [ "$(wc -l < "$work/cells")" -eq "$branches" ]
    [ "$(sha "$work/cells")" = "$matrix" ]
    [ "$(check "$statement" "$certificate" controls)" = "$rows" ]

    # Positive scaling remains a contradiction.
    prefix=$(sed 's/\[\[.*$//' "$certificate")
    weights=$(sed 's/^.*\[\[//;s/\]\]}$//' "$certificate")
    scaled=$(printf '%s' "$weights" | tr '1' '2')
    printf '%s[[%s]]}' "$prefix" "$scaled" > "$work/changed"
    [ "$(check "$statement" "$work/changed" new)" = 14 ]
    for data in "1" "$weights,0" "$weights],[$weights" "0$weights" "9223372036854775808"; do
        printf '%s[[%s]]}' "$prefix" "$data" > "$work/changed"
        reject 'weight or matrix shape'
    done
    changed=$(sed 's/sha256:bf50/sha256:0f50/' "$certificate")
    printf '%s' "$changed" > "$work/changed"
    reject 'base mismatch'
    { cat "$certificate"; printf '\n'; } > "$work/changed"
    reject 'trailing data'

    # Check the inner rule even after deliberately bypassing the
    # statement digest. Swap the endpoints of every shared slice.
    swap='s/x0_s t16_0 t17_0/x0_s t17_0 t16_0/g'
    if [ "$fixture" = same-token ]; then
        swap='s/x0_s t5_0 t6_0/x0_s t6_0 t5_0/g'
        changed=$(sed 's/t5_0 t6_0) (0 : Int)/t5_0 t6_0) (1 : Int)/' "$statement")
        printf '%s' "$changed" > "$work/unsupported"
        [ "$(check "$work/unsupported" "$certificate" inner)" = 1 ]
    fi
    for edit in '$s/ = true/ = false/' '$s/ < / > /' '$s/ = (Makoto.Seq.get/ ≠ (Makoto.Seq.get/' "$swap"; do
        changed=$(sed "$edit" "$statement")
        printf '%s' "$changed" > "$work/false"
        [ "$(check "$work/false" "$certificate" inner)" = 0 ]
        if check "$work/false" "$certificate" new >/dev/null; then
            echo "A changed statement matched the original digest." >&2
            exit 1
        fi
    done
done <<'PINS'
at lex::at#s29.postcondition.1 sha256:be7c0dda271a52c278b957d3cff3d0232dd44d36d1ee8e91781fc462e2bf0ec7 2521ce54c6c2f9979bdaa20a8da93358eb6c72cdd3f96b55821ba5f468a4d069 f9994388f6abaf79b2c47280fa8e6e3cdff56fcefb29a5cbc3f398956ab4c552 4 304 df32535078760f2a9aa447a75767a5be329310528373a880a873f1de11fed81e
same-token lex::same_token#s12.postcondition.1 sha256:2f6aceb4b9a72441ed869954bfdf522d259057f9a847a426039f16b15caf9c97 69eb3889ee2dd1c7487934b14200ca30b80566d3a08ac82164874809a8bbe8d8 bed874d7d55a91d272a0d9ce49fb9812033c9e0cbdda3293bfa18de66623defa 3 137 ee8768108ac6cb1d744b783ae3b25aae5e6107b949524964064930d6319af825
PINS
echo 'Replayed both prepared contextual witnesses, matched 14,262 signed cells and rejected 441 changed coefficients and eight altered statements.'
