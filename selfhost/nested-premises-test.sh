#!/bin/sh
# Five package-driver obligations with nested disjunctive hypotheses.
# Each test pairs the released evidence bytes with the original statement.
set -eu
seed=${1:?expected bootstrap compiler}
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
cases=$here/maintainer/nested-premises
kernel=$here/../crates/kamotsu/src/native_proof/kernel.mkt
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-nested.XXXXXXXX")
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
    if !matches_statement(&s, &goal) { return 3; }
    let mut a: [u64; 65535] = [0; 65535];
    if statement_tree(&s, &mut a) == 0 { return 4; }
    if !bytes_equal(&mode, b"39") && !bytes_equal(&mode, b"40") { return 5; }
    let mut level: usize = 40;
    if bytes_equal(&mode, b"39") { level = 39; }
    let kind = receipt_kind(&s, &evidence, &base, &goal, &id, level);
    print_uint(kind as u64);
    return 0;
}
MKT
sh "$here/input.sh" "$work" "$@" > "$work/input"
"$seed" < "$work/input" > "$work/probe.c"
"${CC:-cc}" -std=c11 -O1 -Werror=return-type "$work/probe.c" -o "$work/probe"

# Read the expected identity from the pinned object, never from the
# receipt under test. Only a changed statement gets a new goal digest.
check() {
    base=$(sed -n 's/^{"base":"\([^"]*\)".*/\1/p' "$1")
    goal=$(sed -n 's/.*"goal":"\([^"]*\)".*/\1/p' "$1")
    id=$(sed -n 's/.*"id":"\([^"]*\)".*/\1/p' "$1")
    if [ "$#" = 6 ]; then goal=$6; fi
    actual=$("$work/probe" "$2" "$3" "$4" "$base" "$goal" "$id") || {
        echo "$id level $4 could not check the bound receipt" >&2
        exit 1
    }
    if [ "$actual" != "$5" ]; then
        echo "$id level $4 returned $actual, expected $5" >&2
        exit 1
    fi
}

# Level 39 only decodes these trees. Level 40 must consume the entire
# preorder derivation and every weight row before counting a tree.
original() {
    receipt=$cases/$1.json
    [ "$(digest evidence "$receipt")" = "$2" ]
    gzip -dc "$cases/$1.statement.gz" > "$work/$1"
    check "$receipt" "$work/$1" "$receipt" 39 1
    check "$receipt" "$work/$1" "$receipt" 40 11
}

change() {
    receipt=$cases/$1.json
    printf '%s' "$(sed "$2" "$receipt")" > "$work/changed"
    if cmp -s "$receipt" "$work/changed"; then
        echo "Missing receipt mutation for $1 ($2)" >&2
        exit 1
    fi
    check "$receipt" "$work/$1" "$work/changed" 40 0
}

# Keep the released base, ID and proof. Bind the edited proposition to
# its independently computed goal digest. It must parse and reach the
# dispatcher at both levels, so a stale digest cannot explain rejection.
alter() {
    receipt=$cases/$1.json
    printf '%s' "$(sed "$2" "$work/$1")" > "$work/edited"
    if cmp -s "$work/$1" "$work/edited"; then exit 1; fi
    printf '%s' "$(sed "s/\"goal\":\"[^\"]*\"/\"goal\":\"sha256:$3\"/" "$receipt")" > "$work/rebound"
    check "$receipt" "$work/edited" "$work/rebound" 39 1 "sha256:$3"
    check "$receipt" "$work/edited" "$work/rebound" 40 0 "sha256:$3"
}

original compiler c55c6232117d158600a99e8b956549e9caaf83395eeddb7de7acd9bf53efdba0
original scan d1736956076034e166d62cd4509b6ff4ef0474eb5ebf5ce2058c14679ccceb82
original statements 1d0b30a1659421a8353b44d8f7ef7cb596797a8ab408642f71fd82b8419bb603
original symbols 6e8dc2404dcf452aa83bc71c7d59dcecf7762228b3573cb1c1f10251697d6797

# The named premise must actually be a disjunction in the current branch.
# Reject a neighboring premise, a slot outside the route encoding and
# swapped sibling selectors. Check that neither missing nor extra leaves fit.
change scan 's/"premise":299/"premise":298/'
change compiler 's/"premise":29/"premise":1024/'
change statements 's/{"by":"frames"},{"by":"bounds"}/{"by":"bounds"},{"by":"frames"}/'
change symbols 's/{"by":"congruence"},{"by":"arithmetic_classes"}/{"by":"arithmetic_classes"},{"by":"congruence"}/'
change statements 's/,{"by":"bounds"}\],"translation"/],"translation"/'
change statements 's/\],"translation"/,{"by":"bounds"}],"translation"/'

# Remove or add a complete row, swap the first two unequal rows, and
# invalidate an active thin coefficient and an active frame coefficient.
change statements 's/,\[1\]\]}/]}/'
change statements 's/]]}/],[1]]}/'
change statements 's/"weights":\[\(\[1\]\),\(\[[0-9,]*\]\)/"weights":[\2,\1/'
change compiler 's/\[1,0,1\]/[0,0,0]/'
change statements 's/\[1,0,1,/[0,0,1,/'

# Preserve syntax while changing each part of the supplied identity.
change scan 's/"base":"sha256:0/"base":"sha256:1/'
change scan 's/"goal":"sha256:9/"goal":"sha256:0/'
change scan 's/#s150\./#s151./'

# Make the termination claim require a strict decrease from x1_p to
# itself. Then reverse the arms of hypothesis h30 without changing its
# truth value. Its branch-specific proofs must follow the new order.
alter compiler '$s/- x15_p) </- x1_p) </' fc00fcc689fed7ec068ce84c21e4a50fc4ae4e5382b7d5d4867879ab5db87c89
alter compiler '/^  (h30 :/s/(t7_0 = true) ∨ (t7_0 = false)/(t7_0 = false) ∨ (t7_0 = true)/' 2d51292c3ce57eec0f6695978e1bf55353b7b6b3410e7e4ac94c893565c46b8a

# The first scan leaf uses two inconsistent byte premises and assigns
# zero weight to the claim. Changing h305 removes the contradiction.
alter scan '/^  (h305 :/s/(98 : Int)/(114 : Int)/' 9b11225c2f5011f10cf374453c34918316fd71e7b62f03e618e393d040d6f82f

original catalog 9ccd375e65555872c2ac7f469a24deb50dae49339cb306c446c011052165f70e
printf '%s\n' 'Replayed five nested premise trees and rejected altered identities, branches, weights and propositions.'
