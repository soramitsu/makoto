#!/bin/sh
# The compiler and package driver carry identical raw control goals
# under distinct bases. S0 verified both full releases. Pin their
# evidence objects and replay the two leaves using the Makoto kernel.
set -eu
seed=${1:?expected bootstrap compiler}
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
cases=$here/maintainer/control-components
kernel=$here/../crates/kamotsu/src/native_proof/kernel.mkt
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-control.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
export LC_ALL=C

digest() {
    { printf 'makoto.%s.v1\000' "$1"; cat "$2"; } > "$work/tagged"
    if command -v sha256sum >/dev/null 2>&1; then
        sum=$(sha256sum < "$work/tagged")
    else
        sum=$(shasum -a 256 < "$work/tagged")
    fi
    printf '%s' "${sum%% *}"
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
    let mut level: usize = 39;
    if bytes_equal(&mode, b"old") { level = 38; }
    let kind = receipt_kind(&s, &evidence, &base, &goal, &id, level);
    print_uint(kind as u64);
    return 0;
}
MKT
sh "$here/input.sh" "$work" "$@" > "$work/input"
"$seed" < "$work/input" > "$work/probe.c"
"${CC:-cc}" -std=c11 -O2 -Werror=return-type "$work/probe.c" -o "$work/probe"


check() {
    base=$(sed -n 's/^{"base":"\([^"]*\)".*/\1/p' "$1")
    goal=$(sed -n 's/.*"goal":"\([^"]*\)".*/\1/p' "$1")
    id=$(sed -n 's/.*"id":"\([^"]*\)".*/\1/p' "$1")
    actual=$("$work/probe" "$2" "$3" "$4" "$base" "$goal" "$id")
    if [ "$actual" != "$5" ]; then
        echo "$id $4 returned $actual, expected $5" >&2
        exit 1
    fi
}
original() {
    receipt=$cases/$1-$2.json
    [ "$(digest evidence "$receipt")" = "$3" ]
    check "$receipt" "$work/$2" "$receipt" old 1
    check "$receipt" "$work/$2" "$receipt" current 22
}
for name in expand owner; do
    gzip -dc "$cases/$name.statement.gz" > "$work/$name"
done
original seed expand 9508dc549408132aee7429d57c6dc035f217d0c777d4a9d62f32c0935aee89ca
original seed owner 0d25fb8ba0e1e64581b4c6b09b39f2b50620828e02f29fc2cb76130880149cf2
original package expand 788cdb55da0aed205e78f3bc87e20cc6dfc1bec2bfe3135f2b11c1e6f371186e
original package owner 22b88350dfe00ef170594f1a404efc16cb0af2d7386286bcf620a6a12723eb37

# A changed envelope must still be checked against the original identity.
# A changed proposition reaches the derivation with its original weights.
change() {
    original=$cases/seed-$1.json
    printf '%s' "$(sed "$3" "$original")" > "$work/changed"
    if cmp -s "$original" "$work/changed"; then exit 1; fi
    check "$original" "$work/$1" "$work/changed" current "$2"
}
alter() {
    original=$cases/seed-$1.json
    printf '%s' "$(sed "$3" "$work/$1")" > "$work/edited"
    if cmp -s "$work/$1" "$work/edited"; then exit 1; fi
    check "$original" "$work/edited" "$original" inner "$2"
}

# Perturb the first coefficient of every matrix, keeping its shape.
# The two sparse leaves and all 14 class matrices must be consumed.
for name in owner expand; do
    total=4
    if [ "$name" = owner ]; then total=12;fi
    prefix='"weights":\['
    row=1
    while [ "$row" -le "$total" ]; do
        if grep -q "$prefix\\[1\\]" "$cases/seed-$name.json"; then
            change "$name" 0 "s/\\($prefix\\)\\[1\\]/\\1[0]/"
        else
            change "$name" 0 "s/\\($prefix\\)\\[1,/\\1[2,/"
        fi
        prefix="$prefix"'\[[0-9,]*\],'
        row=$((row + 1))
    done
done

for name in owner expand; do
    change "$name" 0 's/,\[1\]\]}/]}/'
    change "$name" 0 's/]]}/],[1]]}/'
    change "$name" 0 's/"weights":\[\[1,/"weights":[[1,0,/'
    change "$name" 0 's/"weights":\[\[1,/"weights":[[-1,/'
    # Unrecognized selectors and prepared envelopes remain decode-only.
    # A complete replay must refuse any result of 1.
    change "$name" 1 's/"sparse","arithmetic_classes"/"arithmetic_classes","sparse"/'
    change "$name" 1 's/,"arithmetic_classes"//'
    change "$name" 1 's/"sparse"/"sparse","sparse"/'
    change "$name" 1 's/"profile"/"prepared":true,"profile"/'
    change "$name" 0 's/linear\/4/linear\/3/'
    change "$name" 0 's/termination/overflow/'
    change "$name" 0 's/"goal":"sha256:b/"goal":"sha256:0/'
    change "$name" 0 's/}$//'
    check "$cases/seed-$name.json" "$work/$name" "$cases/package-$name.json" current 0
    alter "$name" 0 '$s/x4_p/x1_p/'
    alter "$name" 0 '$s/) < (/) > (/'
    alter "$name" 0 '$s/ - x1_p))/ - x4_p))/'
done
alter owner 0 '/^  (h86 :/s/= true/= false/'
alter owner 0 '/^  (h224 :/s/= false/= true/'
alter owner 0 '/^  (h225 :/s/x0_step/x1_p/'
alter expand 0 '/^  (h20 :/s/= true/= false/'
alter expand 0 '/^  (h247 :/s/x2_p/x1_p/'
alter expand 0 '/^  (h248 :/s/x3_p/x1_p/'
printf '%s\n' 'Checked both compiler and package control pairs, all 16 matrix mutations and changed propositions.'
