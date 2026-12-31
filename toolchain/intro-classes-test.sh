#!/bin/sh
# Recheck the original introduction trees from the library kit. The
# matrix pins cover every signed cell of the independent S0 trace,
# including the congruence singleton and all ordered arithmetic splits.
set -eu
seed=${1:?expected bootstrap compiler}
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
fixtures=$here/maintainer/intro-classes
kernel=$here/../crates/kamotsu/src/native_proof/kernel.mkt
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-intro-classes.XXXXXXXX")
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
sed 's/^fn intro_class_plan(/pub fn intro_class_plan(/' "$here/tools/focus.mkt" > "$work/focus.mkt"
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
use focus::intro_class_plan;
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
    let mut level: usize = 23;
    if bytes_equal(&mode, b"old") { level = 22; }
    let kind = receipt_kind(&s, &evidence, &base, &goal, &id, level);
    if bytes_equal(&mode, b"paired") || bytes_equal(&mode, b"mixed") {
        let mut plan: Vec<u8> = vec_new();
        if kind != 11 || !intro_class_plan(&s, bytes_equal(&mode, b"mixed"), &mut plan) { return 3; }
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
for shape in paired mixed; do
    statement=$fixtures/$shape.statement
    cert=$fixtures/$shape.certificate
    if [ "$shape" = paired ]; then
        id='symbols::type_code_in#s448.postcondition.3'
        goal=sha256:87dc032c3c8aa497e93f96b94dcbe82a2184a87b82a6852b7f4b030ed1b4d4b1
        [ "$(sha "$statement")" = fb45c377130e950065eea3d4a9961f16e1949b93288c5515033df2ffa755549c ]
        [ "$(sha "$cert")" = 4b661bb91cf37a91f48f7d2608d71e58476fba60f1e1725f178a0792e7118a42 ]
        offset=400000000
        cells=a4d2aa5396d1227c3015e8f4711b6b76e42f5838db360b458be47ebf93cc86a6
    else
        id='symbols::type_code_in#s397.postcondition.3'
        goal=sha256:0aea895e10311e3e6ecea64bf57ff591d65fe546b55fcf527c1949068e55099f
        [ "$(sha "$statement")" = 94ccf27af5e98b80789b16a31759be7a7b5631a15d1643325f742560ad571071 ]
        [ "$(sha "$cert")" = c5f67a24ff40c82d51b089e38961016cd9ba2c9b6374403c06f12f6b72fcb039 ]
        offset=2640000000
        cells=c6bdaf43f8089acd14bc3e172ea378a2989d8a92896c94f3fdb1dacd27769293
    fi
    [ "$(probe "$statement" "$cert" old)" = 1 ]
    probe "$statement" "$cert" "$shape" > "$work/plan"
    [ "$(sha "$work/plan")" = "$cells" ]

    # Reject tampering in the first and last branches, missing and
    # extra branches, an extra weight and a malformed integer.
    invalid 's/1\]/0]/'
    invalid 's/1\]\]}$/0]]}/'
    invalid 's/,\[[0-9,]*\]\]}$/]}/'
    invalid 's/\]\]}$/],[1]]}/'
    invalid 's/\]\]}$/,0]]}/'
    invalid 's/1\]/-1]/'
    invalid 's/"goal":"sha256:./"goal":"sha256:e/'
    invalid 's/\.postcondition\.3"/.postcondition.5"/'

    # Replacing an arithmetic selector by a singleton cannot consume
    # the submitted branch sequence.
    invalid 's/arithmetic_classes/bounds/'

    # This arm no longer contradicts the value range of the offset.
    # Reject both its stale digest and the weights under its new premise.
    printf '%s' "$(sed '$s/(11 : Int)/('"$offset"' : Int)/' "$statement")" > "$work/changed"
    rc=0
    probe "$work/changed" "$cert" current > "$work/out" || rc=$?
    [ "$rc" = 2 ] && [ ! -s "$work/out" ] || exit 1
    [ "$(probe "$work/changed" "$cert" inner)" = 0 ]

    # A satisfiable guard proves both equalities. Change each child
    # in turn and exercise replay directly, without the digest gate.
    printf '%s' '∀ (x0_x : Int),
  (h1 : ((0 : Int) ≤ x0_x) ∧ (x0_x ≤ (18446744073709551615 : Int))) →
  ((x0_x = (0 : Int)) ∨ ((0 : Int) = x0_x)) → ((x0_x = (0 : Int)) ∧ ((0 : Int) = x0_x))' > "$work/true"
    printf '%s' "$(sed 's/\[\[.*$/[[1],[1]]}/' "$cert")" > "$work/modified"
    [ "$(probe "$work/true" "$work/modified" inner)" = 11 ]
    printf '%s' "$(sed '$s/→ ((x0_x = (0/→ ((x0_x = (1/' "$work/true")" > "$work/false"
    [ "$(probe "$work/false" "$work/modified" inner)" = 0 ]
    printf '%s' "$(sed '$s/∧ ((0/∧ ((1/' "$work/true")" > "$work/false"
    [ "$(probe "$work/false" "$work/modified" inner)" = 0 ]

    # With x0 = 1 the premise holds but the first conjunct is false.
    # A singleton for both claims must not pass by selecting x0 = 0.
    printf '%s' '∀ (x0 : Int),
  (h1 : True) →
  ((x0 = (0 : Int)) ∨ (x0 = (1 : Int))) → ((x0 = (0 : Int)) ∧ (x0 = (0 : Int)))' > "$work/false"
    [ "$(probe "$work/false" "$work/modified" inner)" = 0 ]
done
printf '%s\n' 'Verified both introduction trees, 21 S0 matrices and negative controls.'

