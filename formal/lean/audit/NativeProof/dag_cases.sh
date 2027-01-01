#!/usr/bin/env bash
# Reproduce the five lowering audits in independent packages.
set -euo pipefail
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd "$here/../../../.." && pwd -P)
usage() { echo 'Usage: dag_cases.sh [--harness FILE] [--runner FILE] [--lean-path PATH]'; }
harness=
runner=
modules=$root/formal/lean/.lake/build/lib/lean
while [[ $# -gt 0 ]]; do
    case "$1" in
        --harness) harness=$2; shift 2 ;;
        --runner) runner=$2; shift 2 ;;
        --lean-path) modules=$2; shift 2 ;;
        -h|--help) usage; exit 0 ;;
        *) usage >&2; exit 2 ;;
    esac
done
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-lowering-cases.XXXXXXXX")
work=$(CDPATH='' cd "$work" && pwd -P)
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
source "$here/dag_replay/tools.sh"
build_dag_tools
export MAKOTOC
args=(--harness "$PROOF_OBSERVE" --lean-path "$modules" --goal 'balance::lower#d.lemma.1')
if [[ -n $runner ]]; then args+=(--runner "$runner"); fi
audit_case() {
    local name=$1 pkg=$work/$1 fixture=$here/dag_replay/fixture/$1
    shift
    mkdir -p "$pkg/src"
    cp "$here/source_case/fixture/Kamotsu.toml.in" "$pkg/Kamotsu.toml"
    echo 'fn noop() {}' > "$pkg/src/balance.mkt"
    cp "$fixture.proof.mkt" "$pkg/src/balance.proof.mkt"
    if [[ -f $fixture.spec.mkt ]]; then cp "$fixture.spec.mkt" "$pkg/src/balance.spec.mkt"; fi
    bash "$here/dag_witness.sh" --package "$pkg" "${args[@]}" "$@"
}
audit_case direct --release --controls
audit_case contextual --selector contextual
audit_case division --selector contextual
audit_case equivalence --selector direct
audit_case recursive --selector recursive --controls
