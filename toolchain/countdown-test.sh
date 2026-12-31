#!/bin/sh
# Recheck a released unprepared focused countdown and every signed matrix
# cell without taking a matrix or an observer as input.
set -eu
seed=${1:?expected bootstrap compiler}
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
fixtures=$here/maintainer/focused-countdown
kernel=$here/../crates/kamotsu/src/native_proof/kernel.mkt
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-focused-countdown.XXXXXXXX")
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
[ "$(sha "$statement")" = 8c927521b9938180174b8dfbaf54f272cebb7a59b8f25ce81355ac84f0a2dfe0 ]
[ "$(sha "$cert")" = 7a5547fe5225a4cfef5a5abdc4adac7ffcd74eaf73d225687956f67713909339 ]

# Expose the private entry points in this disposable test module only.
set -- receipts intro focused observed projection selection countdown focus component ranges lower branches binding claim logic reduce statement variant witness bundle digest files
for name do
    cp "$here/tools/$name.mkt" "$work/"
    if [ -f "$here/tools/$name.spec.mkt" ]; then cp "$here/tools/$name.spec.mkt" "$work/"; fi
done
sed 's/^fn receipt_kind(/pub fn receipt_kind(/' "$here/tools/receipts.mkt" > "$work/receipts.mkt"
sed 's/^fn focus_graph(/pub fn focus_graph(/' "$here/tools/countdown.mkt" > "$work/countdown.mkt"
[ "$(tail -n 1 "$kernel")" = 'fn main() {}' ]
for module in branches focus; do sed '$d' "$kernel" >> "$work/$module.mkt"; done
for module do printf 'mod %s;\n' "$module"; done > "$work/main.mkt"
cat >> "$work/main.mkt" <<'MKT'
use receipts::receipt_kind;
use countdown::focus_graph;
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
    if !argument(1, &mut path) || !argument(2, &mut file) || !argument(3, &mut mode) { return 2; }
    if !read_file(&path, &mut s) || !read_file(&file, &mut evidence) { return 2; }
    let base = b"sha256:6c0b90a0f3f33a64a1eeff16f2f78016fd5a0f7455dcb94ff2574dff8af6505a";
    let goal = b"sha256:fdbcd65f8e007a864a98556d0881302f79ddc6e18aecf1c412a2bcd8ee309b23";
    let id = b"expr::type_expression#s201.termination.1";
    // Statement mutations deliberately exercise the inner proof checker.
    if !bytes_equal(&mode, b"inner") && !matches_statement(&s, &goal) { return 2; }
    let mut level: usize = 2;
    if bytes_equal(&mode, b"original") { level = 1; }
    let kind = receipt_kind(&s, &evidence, &base, &goal, &id, level);
    if bytes_equal(&mode, b"matrix") {
        if kind != 10 { return 1; }
        let mut graph: Vec<u8> = vec_new();
        if !focus_graph(&s, &mut graph) { return 1; }
        if !matrices(&graph) { return 1; }
    } else { print_uint(kind as u64); }
    0
}
MKT
sh "$here/input.sh" "$work" "$@" > "$work/input"
"$seed" < "$work/input" > "$work/probe.c"
"${CC:-cc}" -std=c11 -O2 -Werror=return-type "$work/probe.c" -o "$work/probe"
probe=$work/probe
"$probe" "$statement" "$cert" matrix > "$work/matrix"
[ "$(wc -l < "$work/matrix")" -eq 1 ]
[ "$(sha "$work/matrix")" = 18b3011a25320c528f3a59f84c2a7865507aa7a5686b7030f2ecab270485b953 ]
[ "$("$probe" "$statement" "$cert" original)" = 1 ]
[ "$("$probe" "$statement" "$cert" inner)" = 10 ]

# Every positive weight proves the same contradiction. Reject a zero
# weight, extra branches, bad dimensions, malformed integers and trailing data.
head=$(sed 's/\[\[.*$//' "$cert")
for weights in '[[2]]' '[[9223372036854775807]]'; do
    printf '%s%s}' "$head" "$weights" > "$work/changed"
    [ "$("$probe" "$statement" "$work/changed" expanded)" = 10 ]
done
refuse() {
    value=$("$probe" "$statement" "$work/changed" expanded)
    if [ "$value" != 0 ]; then echo "Expected strict refusal for $1, received $value" >&2; exit 1; fi
}
for weights in '[[0]]' '[[1,0]]' '[[1],[1]]' '[[]]' '[]' '[[-1]]' '[[ 1]]' '[[01]]' '[[9223372036854775808]]'; do
    printf '%s%s}' "$head" "$weights" > "$work/changed"
    refuse "$weights"
done
for edit in 's/sha256:6c/sha256:7c/' 's/sha256:fd/sha256:ad/' 's/s201/s202/' 's/linear\/4/linear\/3/' 's/"profile"/"prepared":false,"profile"/' 's/}$//'; do
    changed=$(sed "$edit" "$cert")
    printf '%s' "$changed" > "$work/changed"
    refuse "$edit"
done
{ cat "$cert"; printf '\n'; } > "$work/changed"
refuse 'trailing LF'

# Shape checks in the inner verifier are independent of authentication.
# Each modified statement must separately fail its recorded goal digest.
for edit in \
    's/x0_fuel - (1 : Int)/x0_fuel - (0 : Int)/' \
    's/x0_fuel - (1 : Int)/x0_fuel + (1 : Int)/' \
    's/x0_depth < x0_fuel/x0_fuel < x0_depth/' \
    's/x0_depth < x0_fuel/x0_depth < x0_depth/' \
    's/h25 : x0_depth = (x0_fuel - (1 : Int))/h25 : False → (x0_depth = (x0_fuel - (1 : Int)))/' \
    's/h25 : x0_depth = (x0_fuel - (1 : Int))/h25 : True ∨ (x0_depth = (x0_fuel - (1 : Int)))/' \
    's/h7 : ((0 : Int) ≤ x0_fuel)/h7 : ((0 : Int) ≤ x0_limit)/'; do
    changed=$(sed "$edit" "$statement")
    printf '%s' "$changed" > "$work/changed"
    if cmp -s "$work/changed" "$statement"; then exit 1; fi
    [ "$("$probe" "$work/changed" "$cert" inner)" = 1 ]
    rc=0
    "$probe" "$work/changed" "$cert" expanded > "$work/out" || rc=$?
    [ "$rc" = 2 ] && [ ! -s "$work/out" ] || exit 1
done
echo 'Focused countdown witness passed, including 33 signed columns and strict refusal controls.'
