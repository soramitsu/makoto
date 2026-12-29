#!/usr/bin/env bash
# Qualify symbolic call replay on the original source domains. The
# independent witnesses include a control with an inconsistent premise.
set -euo pipefail
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
formal=$(CDPATH='' cd "$here/../.." && pwd -P)
root=$(CDPATH='' cd "$formal/../.." && pwd -P)
usage() {
    echo 'Usage: symbolic_receipt.sh [--kamotsu FILE] [--harness FILE] [--regressions FILE] [--lean-path PATH]'
}
compiler=
harness=
regressions=
modules=$formal/.lake/build/lib/lean
while [[ $# -gt 0 ]]; do
    case "$1" in
        --kamotsu) compiler=$2; shift 2 ;;
        --harness) harness=$2; shift 2 ;;
        --regressions) regressions=$2; shift 2 ;;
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
executable() (
    local kind=$1
    shift
    cd "$root"
    cargo "$@" --message-format=json-render-diagnostics |
        jq -ser --arg kind "$kind" '
            [.[] | select(.target.kind == [$kind] and .executable) | .executable]
            | if length == 1 then .[0] else error("missing unique Cargo executable") end'
)
if [[ -z $regressions ]]; then
    regressions=$(executable test test --release --locked --offline -p kamotsu --test native_proofs --no-run)
fi
case $regressions in /*) ;; *) regressions=$PWD/$regressions ;; esac
tests=(symbolic_models_replay_open_calls_with_guards_and_mutable_results
       symbolic_models_discard_partial_returns_but_preserve_congruence)
(cd "$root/crates/kamotsu" &&
    "$regressions" --exact "${tests[@]}" --test-threads=2 --color=never) | tee "$work/regression.log"
for test in "${tests[@]}"; do grep -Fxq "test $test ... ok" "$work/regression.log"; done

if [[ -z $compiler ]]; then
    compiler=$(executable bin build --release --locked --offline -p kamotsu --bin kamotsu)
fi
if [[ -z $harness ]]; then
    harness=$(executable lib test --locked --offline -p kamotsu --lib --no-run)
fi
cp "$compiler" "$work/kamotsu"
cp "$harness" "$work/observer"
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
help=$("$work/kamotsu" --help 2>&1)
flag=
if [[ $help =~ (^|[[:space:]])--unreviewed([[:space:]]|$) ]]; then flag=--unreviewed; fi
(
    cd "$pkg"
    native() {
        env -i PATH=/usr/bin:/bin:/usr/sbin:/sbin HOME="$work" KAMOTSU_EVIDENCE_CACHE=off "$work/kamotsu" "$@"
    }
    native build --release $flag
    native verify $flag "$artifact.ofuda" "$artifact"
)
(
    unset MAKOTO_AUDIT_GOAL MAKOTO_AUDIT_GOALS MAKOTO_AUDIT_SELECTOR
    export MAKOTO_AUDIT_PACKAGE=$pkg MAKOTO_AUDIT_TRACE=$work/statements.json
    "$work/observer" --exact native_proof::audit::export_identity_inventory --ignored
)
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
