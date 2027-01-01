#!/usr/bin/env bash
# Qualify symbolic call replay on the original source domains. The
# independent witnesses include a control with an inconsistent premise.
set -euo pipefail
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
formal=$(CDPATH='' cd "$here/../.." && pwd -P)
root=$(CDPATH='' cd "$formal/../.." && pwd -P)
usage() {
    echo 'Usage: symbolic_receipt.sh [--kamotsu FILE] [--harness FILE] [--lean-path PATH]'
}
compiler=
harness=
modules=$formal/.lake/build/lib/lean
while [[ $# -gt 0 ]]; do
    case "$1" in
        --kamotsu) compiler=$2; shift 2 ;;
        --harness) harness=$2; shift 2 ;;
        --lean-path) modules=$2; shift 2 ;;
        -h|--help) usage; exit 0 ;;
        *) usage >&2; exit 2 ;;
    esac
done
case $modules in /*) ;; *) modules=$PWD/$modules ;; esac
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-symbolic-receipt.XXXXXXXX")
work=$(CDPATH='' cd "$work" && pwd -P)
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
compiler=$(command -v "${compiler:-${KAMOTSU:-kamotsu}}") || { echo 'KAMOTSU must name the package compiler' >&2; exit 1; }
. "$here/production/tools.sh"
compiler=$(production_frozen_compiler "$compiler")
# Calls with open inputs, guards and mutable results, then the limit on the
# exits of a model. Both parts also change the source and the evidence.
sh "$root/toolchain/package-tests/check.sh" --program "$compiler" proof-symbolic proof-symbolic-limits
MAKOTOC=${MAKOTOC:-${compiler%/*}/makotoc}
if [[ -n $harness ]]; then PROOF_OBSERVE=$harness; fi
production_proof_observer
source "$here/core_decoder/build.sh"
if [[ -z ${RECEIPT_IDENTITY:-} ]]; then
    build_kernel_tool receipt_identity
    RECEIPT_IDENTITY=$work/receipt_identity/target/debug/receipt_identity
fi
if [[ -z ${SYMBOLIC_AUDIT:-} ]]; then
    build_kernel_tool symbolic_audit
    SYMBOLIC_AUDIT=$work/symbolic_audit/target/debug/symbolic_audit
fi

pkg=$work/package
fixture=$here/symbolic_audit
mkdir -p "$pkg/src"
cp "$fixture/Kamotsu.toml.in" "$pkg/Kamotsu.toml"
cp "$here/symbolic_window.mkt" "$pkg/src/window.mkt"
artifact=$pkg/target/release/symbolic
help=$("$work/installation/bin/kamotsu" --help 2>&1)
flag=
if [[ $help =~ (^|[[:space:]])--unreviewed([[:space:]]|$) ]]; then flag=--unreviewed; fi
(
    cd "$pkg"
    native() {
        env -i PATH=/usr/bin:/bin:/usr/sbin:/sbin HOME="$work" KAMOTSU_EVIDENCE_CACHE=off "$work/installation/bin/kamotsu" "$@"
    }
    native build --release $flag
    native verify $flag "$artifact.ofuda" "$artifact"
)
production_observe identity --output "$work/statements.json" --package "$pkg"
"$RECEIPT_IDENTITY" receipt "$artifact.ofuda" "$work/statements.json" \
    "$formal/Makoto/Prelude.lean" "$artifact.evidence"
"$SYMBOLIC_AUDIT" "$artifact.ofuda" "$artifact.evidence" "$work/statements.json" \
    "$fixture/sites.json" "$fixture/Claim.lean.in" "$fixture/FalsePremise.lean.in" > "$work/SymbolicReceipt.lean"
lean=$(cd "$formal" && lake env which lean)
checker=$(cd "$formal" && lake env which leanchecker)
cd "$work"
export LEAN_PATH="$work:$modules:$formal/.lake/build/lib/lean"
"$lean" -j2 -DautoImplicit=false -DwarningAsError=true -Dlinter.unusedVariables=false \
    -DmaxRecDepth=4096 -o SymbolicReceipt.olean SymbolicReceipt.lean
"$checker" SymbolicReceipt
echo 'Replayed 13 original statements, intended conclusions and source-domain witnesses. The inconsistent premise proved the implication and failed the input coverage test.'
