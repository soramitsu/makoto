#!/bin/sh
# Check the Lean proof driver against the pinned Lean 4.30.0.
#   lean-check.sh [COMPILER]     (default target/toolchain/makoto-seed)
#   lean-check.sh --built DIR    with DIR/bin/{prove-lean,prove-lean-tests}
#                                and DIR/share as lean/check.sh leaves them
# Without the pinned Lean only the tests inside the program run.
set -eu
root=$(CDPATH='' cd "$(dirname "$0")/../.." && pwd -P)
cd "$root"
tmp=$(mktemp -d "${TMPDIR:-/tmp}/prove-lean.XXXXXXXX")
tmp=$(CDPATH='' cd "$tmp" && pwd -P)
trap 'chmod -R u+w "$tmp"; rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { echo "prove/lean-check.sh: $*" >&2; exit 1; }
same() { [ "$1" = "$2" ] || fail "$3: expected $1 but found $2"; }
digest() { { printf 'makoto.%s.v1\0' "$1"; cat; } | shasum -a 256 | sed 's/^/sha256:/; s/ .*//'; }
field() { awk -v name="$1" '$1 == name { sub(/^[^ ]* /, ""); print; exit }' "$2"; }

if [ "${1:-}" = --built ]; then built=$(CDPATH='' cd "$2" && pwd -P)
else
    compiler=${1:-target/toolchain/makoto-seed}
    built=$tmp/tree
    mkdir -p "$built/bin" "$built/share/makoto/formal"
    (cd formal && find saniwa -name .lake -prune -o -type f -print | cpio -pdm --quiet "$built/share/makoto/formal")
    sh toolchain/recipe/archive.sh "$tmp/archive" toolchain/prove/lean_cases.mkt
    modules="toolchain/base/diag"
    for name in number json text names value toml digest semver codes schema report manifest files sources policy lock; do
        modules="$modules toolchain/certify/cert_$name"
    done
    modules="$modules toolchain/sources/src_toml toolchain/sources/src_object toolchain/cgen/cg_text toolchain/cgen/cg_files"
    for name in target archive base; do modules="$modules toolchain/recipe/rc_$name"; done
    for name in evidence process measure toolchain verdict base driver; do modules="$modules toolchain/lean/ln_$name"; done
    # The module names have no spaces.
    sh toolchain/build-tool.sh "$compiler" toolchain/prove/lean_cases.mkt "$built/bin/prove-lean" --tests "$built/bin/prove-lean-tests" \
        --std "bytes little_endian path fs directory file_args decimal sha256 byte_index hex utf8 unicode git_tree file_snapshot file_buffer binary64 json byte_writer float_shortest" \
        --embed "$tmp/archive" -- $modules toolchain/prove/pv_lean
fi
"$built/bin/prove-lean-tests"
tool=$built/bin/prove-lean

# The identity of the library and the name of a stored object, from their
# definition and other tools.
for path in $(LC_ALL=C; export LC_ALL; ls formal/lean/Makoto/Proof/*.lean); do
    printf '["%s","%s"]\n' "${path#formal/lean/}" "$(digest source < "$path")"
done > "$tmp/rows"
library=$({ printf '['; paste -s -d , - < "$tmp/rows" | tr -d '\n'; printf ']'; } | digest proof-library)
same "$library" "$("$tool" library | cut -d' ' -f2)" "proof library"
# key BASE GOAL_ID SCRIPT_FILE
key() {
    printf '{"base":"%s","goal":"%s","portfolio":"ukehi_auto/1","proof_library":"%s","script":"%s"}' "$1" "$2" "$library" "$(digest script < "$3")" |
        digest tool | cut -c8-
}
if [ ! -d "${ELAN_HOME:-$HOME/.elan}/toolchains/leanprover--lean4---v4.30.0" ]; then
    echo "prove/lean-check.sh: the pinned Lean 4.30.0 is absent" >&2; exit 0; fi

cd "$tmp"
printf 'import Makoto.Prelude\nimport Makoto.Proof.Termination\n\nnamespace MakotoPkg\nnoncomputable section\n\nend\nend MakotoPkg\n' > defs
# Twenty goals. The seventh and the last are false.
awk 'BEGIN {
    printf "import MakotoPkg.Defs\n\nnamespace MakotoPkg.Goals\n\n"
    for (i = 1; i <= 20; i++) printf "def G%d : Prop :=\n  %s\n\n", i, i == 7 || i == 20 ? "False" : "∀ (x : Int), " i " < x → " i " ≤ x + x"
    printf "end MakotoPkg.Goals\n"
}' > goals
id() { echo "main::fixture#s$1.assert.1"; }
ids=; jobs=
printf ukehi_auto > auto
printf 'intro x h\nomega' > omega
for i in 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20; do
    script=auto
    [ "$i" != 3 ] || script=omega
    ids="$ids $(id "$i")"
    jobs="$jobs $(id "$i") $script"
done
"$tool" build work defs goals $ids > base || { cat base >&2; fail "the base was not built"; }
base=$(field directory base)
own=$(field base base)

# Several processes make every proof there is and store each once.
"$tool" attempt "$base" store 1 3 first $jobs > cold
same 18 "$(grep -c '^accepted' cold)" "new proofs"
same 'no_evidence W0006' "$(sed -n 7p cold | cut -c1-17)" "the seventh goal"
same 'no_evidence W0006' "$(sed -n 20p cold | cut -c1-17)" "the last goal"
same 18 "$(ls store | wc -l | tr -d ' ')" "stored objects"
n=0
set -- $jobs
while [ "$#" -gt 0 ]; do
    n=$((n+1))
    case "$n" in 7|20) [ ! -e "store/$(key "$own" "$1" "$2")" ] || fail "a stored object without a proof" ;;
        *) cmp "first.$n" "store/$(key "$own" "$1" "$2")" ;; esac
    shift 2
done
[ -z "$(ls -A "${TMPDIR:-/tmp}" | grep "^\.saniwa-$$-" || :)" ]

# One process without a store has the same answers and writes nothing.
"$tool" attempt "$base" - 0 1 alone $(id 1) auto $(id 7) auto $(id 3) omega > alone & alone=$!
# Stored objects are replayed. One for another goal and one that was
# changed prove nothing, and a link is not read.
cp -R store other
cp "other/$(key "$own" "$(id 1)" auto)" "other/$(key "$own" "$(id 2)" auto)"
printf ' ' >> "other/$(key "$own" "$(id 4)" auto)"
linked=other/$(key "$own" "$(id 5)" auto)
mv "$linked" moved
ln -s "$PWD/moved" "$linked"
"$tool" attempt "$base" other 1 2 second $jobs > warm
wait "$alone"
same accepted "$(sed -n 1p alone | cut -d' ' -f1)" "the first goal alone"
same no_evidence "$(sed -n 2p alone | cut -d' ' -f1)" "the seventh goal alone"
cmp first.1 alone.1
cmp first.3 alone.3
same 15 "$(grep -c '^stored' warm)" "stored proofs"
same 'rejected W0103' "$(sed -n 2p warm | cut -c1-14)" "an object for another goal"
same 'rejected W0100' "$(sed -n 4p warm | cut -c1-14)" "a changed object"
same accepted "$(sed -n 5p warm | cut -d' ' -f1)" "the goal behind a link"
same 18 "$(ls store | wc -l | tr -d ' ')" "stored objects at the end"
echo "prove/lean-check.sh: passed"
