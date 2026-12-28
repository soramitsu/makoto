#!/bin/sh
# The S0 prepared witness for files::argument includes two disjoint
# branches. Regenerate every signed matrix cell from the original claim.
set -eu
seed=${1:?expected bootstrap compiler}
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
fixtures=$here/maintainer/prepared-classes
kernel=$here/../crates/kamotsu/src/native_proof/kernel.mkt
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-prepared-classes.XXXXXXXX")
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

# Expose the private entry points only in this disposable test package.
set -- receipts intro focused observed projection selection countdown focus component ranges lower branches binding claim logic reduce statement variant witness bundle digest files
for name do
    cp "$here/tools/$name.mkt" "$here/tools/$name.spec.mkt" "$work/"
done
sed 's/^fn receipt_kind(/pub fn receipt_kind(/' "$here/tools/receipts.mkt" > "$work/receipts.mkt"
sed 's/^fn prepared_plan(/pub fn prepared_plan(/' "$here/tools/focus.mkt" > "$work/focus.mkt"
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
use focus::prepared_plan;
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
    let mut level: usize = 31;
    if bytes_equal(&mode, b"old") { level = 30; }
    let kind = receipt_kind(&s, &evidence, &base, &goal, &id, level);
    if bytes_equal(&mode, b"matrix") {
        let mut plan: Vec<u8> = vec_new();
        if kind != 20 || !prepared_plan(&s, &mut plan) { return 3; }
        print_bytes(&plan);
    } else { print_uint(kind as u64); }
    return 0;
}
MKT
sh "$here/input.sh" "$work" "$@" > "$work/input"
"$seed" < "$work/input" > "$work/probe.c"
"${CC:-cc}" -std=c11 -O2 -Werror=return-type "$work/probe.c" -o "$work/probe"

probe() {
    "$work/probe" "$1" "$2" "$3" "$base" "$goal" "$id"
}

invalid() {
    printf '%s' "$(sed "$1" "$cert")" > "$work/modified"
    ! cmp -s "$cert" "$work/modified" || exit 1
    [ "$(probe "$statement" "$work/modified" current)" = 0 ]
}

base=sha256:bf50351064bc240cdf2342d3a01e3be1f5174679f2ff25dc63c1a701bc44b9cb
goal=sha256:5f6715acb70b018099b10aeb3bafefacd77017a35ba0a331cdaeca3d84926b77
id='files::argument#s14.postcondition.1'
statement=$fixtures/statement
cert=$fixtures/certificate
[ "$(sha "$statement")" = 9674b793d0e30ee944c010ecad24f9d658b3ad0e15f1213aafd414ab8e737194 ]
[ "$(sha "$cert")" = dce9f516f8312f22079e32c9161018085634392d5737810474d2183aec51f6e5 ]
[ "$(probe "$statement" "$cert" old)" = 1 ]
probe "$statement" "$cert" matrix > "$work/plan"
[ "$(wc -c < "$work/plan")" -eq 5172 ]
[ "$(sha "$work/plan")" = 98020865bb750e3ae995bfc1ee1b381f97451cf089fc2c2c4fe34c0885594ab3 ]

# A witness without the preparation flag stays outside the new rule.
printf '%s' "$(sed 's/"prepared":true,//' "$cert")" > "$work/modified"
[ "$(probe "$statement" "$work/modified" current)" = 1 ]
invalid 's/"prepared":true/"prepared":false/'
invalid 's|linear/4|linear/3|'
invalid 's/"goal":"sha256:./"goal":"sha256:e/'
invalid 's/#s14/#s15/'
invalid 's/\[\[0,0,1/[[0,0,0/'
invalid 's/\],\[1,/],[0,/'
invalid 's/\],\[1,/],[-1,/'
invalid 's/,\[[0-9,]*\]\]}$/]}/'
invalid 's/\]\]}$/],[1]]}/'
invalid 's/\]\]}$/,0]]}/'

# The lower bound can be attained at a zero-length copy. The upper
# bound can be attained at length 4096. A conditional slice equality
# cannot be reused with arbitrary or reversed endpoints.
for change in '$s/≥/>/' '$s/(4096 : Int)/(4095 : Int)/' \
    '$s/(4096 : Int)/(-4096 : Int)/' '$s/x0_saved = true/x0_saved = false/' \
    '/^  (h34 :/s/x1_buffer t5_0 t6_0/x1_buffer t5_0 x0_i/' \
    '/^  (h34 :/s/x1_buffer t5_0 t6_0/x1_buffer t6_0 t5_0/'
do
    printf '%s' "$(sed "$change" "$statement")" > "$work/changed"
    if cmp -s "$statement" "$work/changed"; then exit 1; fi
    rc=0
    probe "$work/changed" "$cert" current > "$work/out" || rc=$?
    [ "$rc" = 2 ] && [ ! -s "$work/out" ] || exit 1
    [ "$(probe "$work/changed" "$cert" inner)" = 0 ]
done
# A different signed lower bound is compatible with the proof. It
# affects two rows that carry no weight in either branch.
printf '%s' "$(sed 's/(-9223372036854775808 : Int)/(-123 : Int)/g' "$statement")" > "$work/changed"
[ "$(probe "$work/changed" "$cert" inner)" = 20 ]
printf '%s\n' 'Verified prepared class matrices and signed slice controls.'

