#!/bin/sh
# Recheck the ordered premise splits from the library kit. The
# matrix pins cover every signed cell of the independent S0 trace,
# including the bounds singleton and all ordered arithmetic splits.
set -eu
seed=${1:?expected bootstrap compiler}
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
fixtures=$here/maintainer/premise-splits
kernel=$here/../crates/kamotsu/src/native_proof/kernel.mkt
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-premise-splits.XXXXXXXX")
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
sed 's/^fn premise_plan(/pub fn premise_plan(/' "$here/tools/focus.mkt" > "$work/focus.mkt"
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
use focus::premise_plan;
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
    let mut level: usize = 24;
    if bytes_equal(&mode, b"old") { level = 23; }
    let kind = receipt_kind(&s, &evidence, &base, &goal, &id, level);
    if bytes_equal(&mode, b"introduced") || bytes_equal(&mode, b"resolver") || bytes_equal(&mode, b"symbols") {
        let mut index: usize = 480;
        if bytes_equal(&mode, b"resolver") { index = 67; }
        if bytes_equal(&mode, b"symbols") { index = 204; }
        let mut plan: Vec<u8> = vec_new();
        if kind != 11 || !premise_plan(&s, index, bytes_equal(&mode, b"introduced"), &mut plan) { return 3; }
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
for shape in introduced resolver symbols; do
    statement=$fixtures/$shape.statement
    cert=$fixtures/$shape.certificate
    case "$shape" in
        introduced)
            id='symbols::type_code_in#s483.postcondition.3'
            goal=sha256:b3466ff6566ebc4b71fe8b2cacc326e1576afc253001a2a6747fc68fcc93f940
            [ "$(sha "$statement")" = 4f34d36c4584bd42141062421d59a6d5f5416adb2d86c41f23b55c0bb18e02ee ]
            [ "$(sha "$cert")" = 896951e392a814d70b8ac8d7d187f31ceb5c82df606b25fbe83ed7da8264d813 ]
            cells=7323d49448e415cf7249d6b8c63ba24ce3725bbf007b718681cd2785e7cae080
            ;;
        resolver)
            id='resolver::resolver_discover#s10.invariant_preserved.1'
            goal=sha256:a5e163649f8cb2f059c425d74ff9279a2971b1ef702324d3c685bff2bb729c17
            [ "$(sha "$statement")" = 60ddfe7b334f6c0e2cb1294204a0933e0075e487426b40723ec15025c84d2e4d ]
            [ "$(sha "$cert")" = ce07bb96e87acae895b6b8a0886a5bfe8ec7a04aca4b157b9f84e2e6e08c724f ]
            cells=295266853931bf66a70c13b8b4ce7de171dea47829d9b2706cfc50d5fc06f6d7
            ;;
        symbols)
            id='symbols::binding#s110.invariant_preserved.1'
            goal=sha256:c7d5c0d652cdf0b87d0338a361bab4b5dd15ec9a8c568ab1b26b29abd2630552
            [ "$(sha "$statement")" = a354c67ddb39dae54dd665791068eecc4a5b8558230dd48456a9ce85c2168221 ]
            [ "$(sha "$cert")" = caed1afdf0092df74e891c1489842094c16f993bd5daaa9e1f1e3c1a1dfdeb4e ]
            cells=1f717d929cf86d596a0685259fb82cb3e570166bb828026f37bca36814b745c0
            ;;
    esac
    [ "$(probe "$statement" "$cert" old)" = 1 ]
    probe "$statement" "$cert" "$shape" > "$work/plan"
    [ "$(sha "$work/plan")" = "$cells" ]

    # No replacement of an unrelated or non-disjunctive hypothesis.
    invalid 's/"premise":[0-9]*/"premise":0/'
    invalid 's/"premise":[0-9]*/"premise":1024/'
    invalid 's/"premise":[0-9]*/"premise":01/'
    invalid 's/"goal":"sha256:./"goal":"sha256:e/'
    invalid 's/1\]/0]/'
    invalid 's/1\]\]}$/0]]}/'
    invalid 's/,\[[0-9,]*\]\]}$/]}/'
    invalid 's/\]\]}$/],[1]]}/'
    invalid 's/\]\]}$/,0]]}/'
    invalid 's/1\]/-1]/'

    # Test the existing arithmetic or bounds proof on changed input.
    case "$shape" in
        introduced) change='$s/(11 : Int)/(2020000000 : Int)/' ;;
        resolver) change='/^  (h32 :/s/(17 : Int)/(18 : Int)/' ;;
        symbols) change='/^  (h190 :/s/(Makoto.Seq.len x0_s)/(18446744073709551615 : Int)/' ;;
    esac
    printf '%s' "$(sed "$change" "$statement")" > "$work/changed"
    if cmp -s "$statement" "$work/changed"; then exit 1; fi
    [ "$(probe "$work/changed" "$cert" inner)" = 0 ]

    # Both styles of split apply to the same satisfiable disjunction.
    # Place it either as the introduced guard or as the second premise.
    if [ "$shape" = introduced ]; then
        printf '%s' '∀ (x0_x : Int),
  (h1 : ((0 : Int) ≤ x0_x) ∧ (x0_x ≤ (18446744073709551615 : Int))) →
  ((x0_x = (0 : Int)) ∨ ((0 : Int) = x0_x)) → ((x0_x = (0 : Int)) ∧ ((0 : Int) = x0_x))' > "$work/true"
    else
        printf '%s' '∀ (x0_x : Int),
  (h1 : ((0 : Int) ≤ x0_x) ∧ (x0_x ≤ (18446744073709551615 : Int))) →
  (h2 : (x0_x = (0 : Int)) ∨ ((0 : Int) = x0_x)) →
  (x0_x = (0 : Int)) ∧ ((0 : Int) = x0_x)' > "$work/true"
    fi
    printf '%s' "$(sed 's/"premise":[0-9]*/"premise":1/;s/\[\[.*$/[[1],[1],[1]]}/' "$cert")" > "$work/modified"
    [ "$(probe "$work/true" "$work/modified" inner)" = 11 ]

    # At x = 1 the right arm holds and both conclusions are false.
    printf '%s' "$(sed 's/∨ ((0/∨ ((1/' "$work/true")" > "$work/false"
    rc=0
    probe "$work/false" "$cert" current > "$work/out" || rc=$?
    [ "$rc" = 2 ] && [ ! -s "$work/out" ] || exit 1
    [ "$(probe "$work/false" "$work/modified" inner)" = 0 ]
    # At x = 0 each changed conjunct independently makes the goal false.
    printf '%s' "$(sed '$s/(x0_x = (0 : Int)) ∧/(x0_x = (1 : Int)) ∧/' "$work/true")" > "$work/false"
    [ "$(probe "$work/false" "$work/modified" inner)" = 0 ]
    printf '%s' "$(sed '$s/∧ ((0/∧ ((1/' "$work/true")" > "$work/false"
    [ "$(probe "$work/false" "$work/modified" inner)" = 0 ]
done
printf '%s\n' 'Verified three premise splits, 56 S0 matrices and negative controls.'

