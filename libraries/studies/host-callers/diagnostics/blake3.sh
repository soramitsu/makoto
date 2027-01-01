#!/bin/sh
# Compare BLAKE3 streams with the archived output prefixes and check their proofs.
#   blake3.sh EXPORT [--seed SEED | --vectors FILE] [--steps TOOLS]
#             [--controls KAMOTSU PROOFS]
# EXPORT contains the package blake3 of a client or peer export made with
# --original. Any other source of the module is refused. It is compiled by
# toolchain/maintainer/vectors.sh --blake3-stream, for which BIN names the
# toolchain directory. --seed also generates the vectors again with the
# independent reference, and --vectors compares an earlier output of it.
# --steps runs the module in the reference interpreter, in which every contract
# check must be decided, and prints the steps and the checks held. TOOLS is
# made by ../../core.sh TOOLS makotoc blake3-steps. --controls measures the
# proofs of a program that only imports the module. Exactly the twelve known
# assertions on wide inputs may be open, and each edit of controls/blake3.tsv
# must reopen its goals. PROOFS is the program of ../../proofs.sh.
set -eu
export LC_ALL=C
usage() {
    echo "usage: blake3.sh EXPORT [--seed SEED | --vectors FILE] [--steps TOOLS] [--controls KAMOTSU PROOFS]" >&2
    exit 2
}
[ "$#" -ge 1 ] || usage
absolute() { case $1 in /*) echo "$1" ;; *) echo "$PWD/$1" ;; esac; }
export=$(CDPATH='' cd "$1" && pwd -P)
shift
seed=
vectors=
steps=
tool=
proofs=
while [ "$#" -gt 0 ]; do
    case $1 in
        --seed) if [ "$#" -lt 2 ] || [ -n "$seed$vectors" ]; then usage; fi; seed=$(absolute "$2"); shift 2 ;;
        --vectors) if [ "$#" -lt 2 ] || [ -n "$seed$vectors" ]; then usage; fi; vectors=$(absolute "$2"); shift 2 ;;
        --steps) [ "$#" -ge 2 ] || usage; steps=$(absolute "$2"); shift 2 ;;
        --controls) [ "$#" -ge 3 ] || usage; tool=$(absolute "$2"); proofs=$(absolute "$3"); shift 3 ;;
        *) usage ;;
    esac
done
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-blake3-study.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
sum() { digest=$(shasum -a 256); echo "${digest%% *}"; }

bundled=$here/blake3_vectors.txt
[ "$(sum < "$bundled")" = 258f7f5157a33f2dc2ffa6d5923c25172793cf3c71db6d60779d68b65d10fae3 ] ||
    { echo "blake3.sh: review the bundled Rust BLAKE3 vectors" >&2; exit 1; }
if [ -n "$seed" ]; then
    vectors=$tmp/reference.txt
    sh "$here/blake3-reference.sh" "$seed" > "$vectors"
fi
if [ -n "$vectors" ]; then
    cmp "$bundled" "$vectors" >&2 || { echo "blake3.sh: other BLAKE3 outputs than the bundled vectors" >&2; exit 1; }
fi
[ -f "$export/blake3/src/blake3.mkt" ] || { echo "blake3.sh: no blake3 in $export" >&2; exit 1; }
(cd "$export" && tar -cf - --exclude blake3/target --exclude blake3/Kamotsu.lock blake3) > "$tmp/package.tar"
mkdir "$tmp/work"
tar -xf "$tmp/package.tar" -C "$tmp/work"
sh "$here/../../../../toolchain/maintainer/vectors.sh" --blake3-stream "$tmp/work/blake3"
if [ -n "$steps" ]; then
    "$steps/makotoc" emit-core --std "$here/../../../../std" "$tmp/work/blake3" > "$tmp/core.json"
    "$steps/blake3-steps" "$tmp/core.json" "$bundled"
fi
[ -n "$tool" ] || exit 0

. "$here/../../prover.sh"
package=$tmp/work/harness
mkdir -p "$package/src"
cat > "$package/Kamotsu.toml" <<'END'
[package]
name = "harness"
version = "0.1.0"
edition = "2027"
[toolchain]
makoto = "0.2.0"
proof_profile = "makoto-linear/4"
[dependencies]
blake3 = {path="../blake3"}

[capabilities]
time = true
END
echo 'fn main() uses time { let now = os_steady_ms(); }' > "$package/src/main.mkt"
KAMOTSU_JOBS=${KAMOTSU_JOBS:-3}
export KAMOTSU_JOBS
(cd "$package" && isolated "$tool" proof-coverage --report "$tmp/coverage.json")
"$proofs" goals "$tmp/coverage.json" harness makoto-linear/4 > "$tmp/goals"
[ "$(head -n 1 "$tmp/goals")" = sha256:6b262aacffe75ccd25a56258c8fbf9403bd811e07a4611f6592e1a0d43407fd9 ] ||
    { echo "blake3.sh: other sources than those of the study, which needs an export with --original" >&2; exit 1; }
tail -n +2 "$tmp/goals" > "$tmp/rows"
[ "$(cut -f 1,2 "$tmp/rows" | sum)" = 1996f00d430ef37e3ac144ee0f6c3f132588ec5f84086e76fe580e38d86738bf ] ||
    { echo "blake3.sh: review the BLAKE3 obligation IDs and classes" >&2; exit 1; }
total=$(($(wc -l < "$tmp/rows")))
{
    for step in 17 20 23 26 29 32 35 38 41 44; do echo "blake3::rust_prefixes#s$step.assert.1"; done
    for step in 8 24; do echo "blake3::rust_derive_key_and_extended_output_for_empty_and_tree_inputs#s$step.assert.1"; done
} | sort > "$tmp/known"
awk -F '\t' '$4 == "open" { print $1 }' "$tmp/rows" | sort > "$tmp/open"
if [ "$total" != 678 ] || ! diff "$tmp/known" "$tmp/open" >&2; then
    echo "blake3.sh: review the BLAKE3 goals and the remaining assertions" >&2
    exit 1
fi
echo "BLAKE3 wide consumer replayed $((total - $(wc -l < "$tmp/open")))/$total obligations"
sh "$here/../../controls.sh" "$tool" "$proofs" "$package" "$tmp/coverage.json" "$here/controls/blake3.tsv"
