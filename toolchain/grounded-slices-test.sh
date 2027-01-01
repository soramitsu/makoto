#!/bin/sh
# Replay four released library-kit slices. The pinned matrix hashes are
# the independent selector's signed cells in branches::matrices order.
set -eu
seed=${1:?expected bootstrap compiler}
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
fixtures=$here/maintainer/grounded-slices
kernel=$here/../crates/kamotsu/src/native_proof/kernel.mkt
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-grounded-slices.XXXXXXXX")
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
use logic::sliced_order;
use component::sliced_premises;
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
    let mut base: Vec<u8> = vec_new();
    let mut goal: Vec<u8> = vec_new();
    let mut id: Vec<u8> = vec_new();
    if !argument(1, &mut path) || !argument(2, &mut file) || !argument(3, &mut mode)
        || !argument(4, &mut base) || !argument(5, &mut goal) || !argument(6, &mut id) { return 2; }
    if !read_file(&path, &mut s) || !read_file(&file, &mut evidence) { return 2; }
    if !bytes_equal(&mode, b"inner") && !matches_statement(&s, &goal) { return 2; }
    let mut level: usize = 21;
    if bytes_equal(&mode, b"old") { level = 19; }
    if bytes_equal(&mode, b"prior") { level = 20; }
    let kind = receipt_kind(&s, &evidence, &base, &goal, &id, level);
    if bytes_equal(&mode, b"matrix") {
        let mut reduced: Vec<u8> = vec_new();
        let mut graph: Vec<u8> = vec_new();
        if kind != 23 || !sliced_premises(&s, &mut reduced) || sliced_order(&reduced)
            || !grounded_graph(&reduced, &mut graph) || !matrices(&graph) { return 1; }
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

# Weight changes affect one complete branch at a time. Scaling every
# coefficient by two preserves the signed contradiction on each branch.
weights() {
    awk -v zero="$1" '
    {
        start = index($0, "[[")
        if (start == 0) exit 1
        printf "%s", substr($0, 1, start + 1)
        n = split(substr($0, start + 2, length($0) - start - 4), rows, /\],\[/)
        if (zero > n) exit 1
        for (r = 1; r <= n; r++) {
            if (r > 1) printf "],["
            m = split(rows[r], row, /,/)
            for (j = 1; j <= m; j++) {
                if (j > 1) printf ","
                printf "%.0f", (r == zero ? 0 : (zero == 0 ? 2 : 1) * row[j])
            }
        }
        printf "]]}"
    }' "$certificate" > "$work/changed"
}

while read -r fixture id goal source_hash cert_hash branches matrix_hash; do
    statement=$fixtures/$fixture.statement
    certificate=$fixtures/$fixture.certificate
    [ "$(sha "$statement")" = "$source_hash" ]
    [ "$(sha "$certificate")" = "$cert_hash" ]
    [ "$(check "$statement" "$certificate" old)" = 1 ]
    [ "$(check "$statement" "$certificate" prior)" = 1 ]
    [ "$(check "$statement" "$certificate" new)" = 23 ]
    if [ "$matrix_hash" != - ]; then
        check "$statement" "$certificate" matrix > "$work/cells"
        [ "$(wc -l < "$work/cells")" -eq "$branches" ]
        [ "$(sha "$work/cells")" = "$matrix_hash" ]
    fi
    weights 0
    [ "$(check "$statement" "$work/changed" new)" = 23 ]
    i=1
    while [ "$i" -le "$branches" ]; do
        weights "$i"
        reject "zero branch $i"
        i=$((i+1))
    done
    changed=$(sed 's/\]\]}$/,0]]}/' "$certificate")
    printf '%s' "$changed" > "$work/changed"
    reject 'extra row'
    changed=$(sed 's/\]\]}$/],[1]]}/' "$certificate")
    printf '%s' "$changed" > "$work/changed"
    reject 'extra branch'
    changed=$(sed 's/sha256:bf50/sha256:0f50/' "$certificate")
    printf '%s' "$changed" > "$work/changed"
    reject 'base mismatch'
    { cat "$certificate"; printf '\n'; } > "$work/changed"
    reject 'trailing data'
    # Bypass the digest comparison to test the inner proof on a false claim.
    sed '$d' "$statement" > "$work/false"
    printf '  (1 : Int) < (0 : Int)' >> "$work/false"
    [ "$(check "$work/false" "$certificate" inner)" = 0 ]
done <<'PINS'
number number::number_read#s85.bounds.1 sha256:dea12736f44b00f5b212c39e67cdd63f911c4e4cfa95e05e7d221c084156cb7f d1dc1425840509a4ecac9063d0dfc98e7d26a098d6bc20ffa3c6e74e054c39b8 0bc019edc7b6dd43855a364069aea94997aec3c38c6ff860c5f9004d8591c751 47 aa9b9e2237129bb216cbadc3d7ad31a341e644f347ba6112c8dd69889852bb02
choice symbols::choice_annotation#s143.overflow.1 sha256:ba8f10bf772128cd06eb9157ccfbdaf7254920eeead9ca628a2bc6344f14af1e f7bcbeca94d4427e95195a9c6b2756e17685afc51200efc3df65f1ae0725f951 b88fc8d29555e6c397891763e300633e9a228b3acbb1d5179d9096bf65f2ac9a 4 fc011e1fc34682265f4ecd0dceab6af137176fd52ca277e0e08be50b16f0e2b3
order symbols::fixed_extent#s14.invariant_preserved.2 sha256:1f43f6955fcfa8a6f185e770fbac0b57490b0579a0fe43edb3b999b2de2015c6 d05dd58a363ee9266c8417764ed243b0508655924d3362c206eeb73b23b7c5ee d806e3e42e6f167c68efc325d37252e50692ac051f6bffeaaac3dfafabb8831f 1 -
long symbols::type_code_in#s688.postcondition.3 sha256:74b1c3f711c48f016320e2bcea86bcc5e6ad5369bf830d374a085325445a36aa 4ec93cdbb2d9d5925ff76cb05b69107abbd9a79dbcef933fd9cd1ad56ef67d6d 69d40c8ca0fe2f0fc1703da03a89781aaafa2c71bb2eca14b65929ccf87838bc 1 -
PINS
echo 'Replayed four grounded slices, matched 61,238 signed cells and rejected 53 zero branches and 20 malformed or changed inputs.'

