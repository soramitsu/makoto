#!/bin/sh
# Replay both relational obligations from the library-kit release. The pinned matrix hashes are
# the independent selector's signed cells in branches::matrices order.
set -eu
seed=${1:?expected bootstrap compiler}
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
fixtures=$here/maintainer/relational-context
kernel=$here/../crates/kamotsu/src/native_proof/kernel.mkt
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-relational-context.XXXXXXXX")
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
use focused::relational_graph;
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
    let mut base: Vec<u8> = vec_new();
    let mut goal: Vec<u8> = vec_new();
    let mut id: Vec<u8> = vec_new();
    if !argument(1, &mut path) || !argument(2, &mut file) || !argument(3, &mut mode)
        || !argument(4, &mut base) || !argument(5, &mut goal) || !argument(6, &mut id) { return 2; }
    if !read_file(&path, &mut s) || !read_file(&file, &mut evidence) { return 2; }
    if !bytes_equal(&mode, b"inner") && !matches_statement(&s, &goal) { return 2; }
    let mut level: usize = 25;
    if bytes_equal(&mode, b"old") { level = 23; }
    if bytes_equal(&mode, b"prior") { level = 24; }
    let kind = receipt_kind(&s, &evidence, &base, &goal, &id, level);
    if bytes_equal(&mode, b"matrix") {
        let mut graph: Vec<u8> = vec_new();
        if kind != 27 || !relational_graph(&s, &mut graph) || !matrices(&graph) { return 1; }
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

matrix=8b5931a23ef414019191a11483c8ab891826a92d69551ad65347858ee6e4abf2
while read -r fixture id goal source_hash cert_hash; do
    statement=$fixtures/$fixture.statement
    certificate=$fixtures/$fixture.certificate
    [ "$(sha "$statement")" = "$source_hash" ]
    [ "$(sha "$certificate")" = "$cert_hash" ]
    [ "$(check "$statement" "$certificate" old)" = 1 ]
    [ "$(check "$statement" "$certificate" prior)" = 1 ]
    [ "$(check "$statement" "$certificate" new)" = 27 ]
    check "$statement" "$certificate" matrix > "$work/cells"
    [ "$(wc -l < "$work/cells")" -eq 1 ]
    [ "$(sha "$work/cells")" = "$matrix" ]

    # Positive scaling preserves the contradiction. In both archived
    # matrices, changing any single coefficient breaks the proof.
    prefix=$(sed 's/\[\[.*$//' "$certificate")
    weights=$(sed 's/^.*\[\[//;s/\]\]}$//' "$certificate")
    scaled=$(printf '%s' "$weights" | tr '1' '2')
    printf '%s[[%s]]}' "$prefix" "$scaled" > "$work/changed"
    [ "$(check "$statement" "$work/changed" new)" = 27 ]
    i=1
    while [ "$i" -le 32 ]; do
        changed=$(printf '%s\n' "$weights" | awk -v i="$i" -F, 'BEGIN{OFS=","} {if (NF != 32) exit 1; $i++; print}')
        printf '%s[[%s]]}' "$prefix" "$changed" > "$work/changed"
        reject "coefficient $i"
        i=$((i+1))
    done
    for data in "1" "$weights,0" "$weights],[$weights" "0$weights" "9223372036854775808"; do
        printf '%s[[%s]]}' "$prefix" "$data" > "$work/changed"
        reject 'weight or matrix shape'
    done
    changed=$(sed 's/sha256:bf50/sha256:0f50/' "$certificate")
    printf '%s' "$changed" > "$work/changed"
    reject 'base mismatch'
    { cat "$certificate"; printf '\n'; } > "$work/changed"
    reject 'trailing data'

    # Check the inner rule after strengthening each endpoint of the
    # claimed range. An unused disjunct has no bearing on the proof.
    for edit in '$s/(65 : Int)/(66 : Int)/' '$s/(90 : Int)/(89 : Int)/'; do
        changed=$(sed "$edit" "$statement")
        printf '%s' "$changed" > "$work/false"
        [ "$(check "$work/false" "$certificate" inner)" = 0 ]
    done
    changed=$(sed '$s/(91 : Int)/(92 : Int)/' "$statement")
    printf '%s' "$changed" > "$work/other"
    [ "$(check "$work/other" "$certificate" inner)" = 27 ]
    if check "$work/other" "$certificate" new >/dev/null; then
        echo "A changed statement matched the original digest." >&2
        exit 1
    fi
done <<'PINS'
first symbols::type_code_in#s782.postcondition.4 sha256:d5cc4215533a010520a67fa13712904b7efce3ed646c8818dc755890cf642747 a2c8e8367e789555e29745d666e4b5725001adcec343ef465b7000058ba0e85b 4ecc6b0fd8b072a6981c726b1e34f2e35abf512e9da7a585b8c6e26c26d271e6
second symbols::type_code_in#s810.postcondition.4 sha256:6b64c1330944b387d67a66980bdc5ae5529766302b3bcfe02f1fe0d04ecb17f1 42116a4cf2cde0b063a2e295c6aa66d930e56c4b6cc565ee0b89d2e7ab460dda 4af2e64b203e16b749ae7c1f4655b2bea27920632498c647d703fa3bd9383ed9
PINS
echo 'Replayed both relational witnesses, matched 1,536 signed cells and rejected 64 changed coefficients and four strengthened endpoints.'

