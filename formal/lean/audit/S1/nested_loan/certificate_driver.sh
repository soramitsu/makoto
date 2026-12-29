#!/usr/bin/env bash
# Shared process adapter. Only the fixed checkout supplies proof templates
# and compiler, harness and Ofuda digests.
set -euo pipefail
set -f
nested=$(cd "$(dirname "$0")" && pwd -P)
s1=$(cd "$nested/.." && pwd -P)
root=$(cd "$s1/../../../.." && pwd -P)
prelude=$root/formal/lean/Makoto/Prelude.lean
pins=$nested/observer/observations.json
source "$nested/observed.sh"
source "$nested/proofs.sh"

usage() {
    if (( linked )); then
        echo 'usage: bash borrow_certificate_link.sh --bundle DIR [--replay | --save DIR] [--emit DIR] [--jobs 1|2]'
    else
        echo 'usage: bash borrow_certificate.sh --bundle DIR [--replay | --save DIR --kamotsu PATH --harness PATH] [--save-tags DIR] [--jobs 1|2]'
    fi
}
invalid() { echo "$*" >&2; usage >&2; exit 2; }
destination() {
    [[ ! -e $1 && ! -L $1 ]] || invalid "Expected a fresh directory at $1"
    printf '%s/%s\n' "$(cd "$(dirname "$1")" && pwd -P)" "$(basename "$1")"
}
bundle='' save='' save_base='' save_link='' save_tags='' compiler='' harness='' emit=''
replay=0 jobs=1 tagged=0
while (( $# )); do
    case $1 in
        --help|-h) usage; exit 0 ;;
        --replay) replay=1; shift; continue ;;
        --*=*) key=${1%%=*}; value=${1#*=} ;;
        --bundle|--jobs|--save|--save-tags|--kamotsu|--harness|--emit)
            [[ $# -ge 2 && $2 != --* ]] || invalid "Missing value after $1"
            key=$1 value=$2; shift ;;
        *) invalid "Unknown option $1" ;;
    esac
    [[ $value ]] || invalid "Missing value after $key"
    case $key in
        --bundle) bundle=$value ;;
        --jobs) jobs=$value ;;
        --save) save=$(destination "$value") ;;
        --save-tags) save_tags=$(destination "$value") ;;
        --kamotsu) compiler=$value ;;
        --harness) harness=$value ;;
        --emit) emit=$(destination "$value") ;;
        *) invalid "Unknown option $key" ;;
    esac
    shift
done
[[ $bundle ]] || invalid 'Specify --bundle'
[[ $jobs == 1 || $jobs == 2 ]] || invalid 'Expected one or two single-threaded Lean jobs'
[[ ! $save || $replay == 0 ]] || invalid '--save and --replay exclude one another'
if (( linked )); then
    [[ ! $save_tags && ! $compiler && ! $harness ]] || invalid 'Certificate input options apply only to borrow_certificate.sh'
    save_link=$save
else
    [[ ! $emit ]] || invalid '--emit applies only to borrow_certificate_link.sh'
    if [[ $save ]]; then
        [[ -f $compiler && -f $harness ]] || invalid '--save requires --kamotsu and --harness'
    else
        [[ ! $compiler && ! $harness ]] || invalid '--kamotsu and --harness require --save'
    fi
    save_base=$save
fi
bundle=$(cd "$bundle" && pwd -P)
folder=${save_base:-$bundle/certificate}
observed=$folder/observed
tag_folder=${save_tags:-$bundle/certificate-tags}
link_folder=${save_link:-$bundle/certificate-link}
if [[ $save_tags || $linked == 1 || ( ! $save_base && -e $tag_folder ) ]]; then tagged=1; fi
job=$(mktemp -d "${TMPDIR:-/tmp}/borrow-certificate.XXXXXXXX")
job=$(cd "$job" && pwd -P)
trap 'rm -rf "$job"' EXIT
trap 'exit 1' INT TERM HUP
build() { sh "$s1/service_build.sh" "$1" "$job/build-$1"; }
S1_BORROW=${S1_BORROW:-$(build s1_borrow)}
"$S1_BORROW" identities "$pins" >"$job/tools"
if [[ $save_base ]]; then
    "$S1_BORROW" tools "$compiler" "$harness" >"$job/candidate"
    cmp "$job/candidate" "$job/tools"
else
    cmp "$job/tools" "$observed/tools.json"
fi
S1_PRODUCTION_DRIVER=${S1_PRODUCTION_DRIVER:-$(build s1_production)}
S1_LOAN_OBSERVER=${S1_LOAN_OBSERVER:-$(build s1_loans)}
export S1_PRODUCTION_DRIVER S1_LOAN_OBSERVER
S1_DATA=${S1_DATA:-$(build s1_data)}
S1_PACKAGE=${S1_PACKAGE:-$(build s1_package)}
KERNEL_MODEL=${KERNEL_MODEL:-$(build kernel_model)}
KERNEL_CASES=${KERNEL_CASES:-$(build kernel_cases)}
SCALAR_SOURCES=${SCALAR_SOURCES:-$(build scalar_sources)}
RECEIPT_IDENTITY=${RECEIPT_IDENTITY:-$(build receipt_identity)}
: >"$job/blank"
echo '["BorrowIndexLinks","AxiomCheck","audit.NativeProof.FieldSliceReceipt","audit.NativeProof.EvidenceRoundtrip","audit.NativeProof.RuntimeTrace"]' >"$job/roots"
bash "$s1/production.sh" gate "$bundle" "$job/roots" "$job"
if [[ $save_base ]]; then
    mkdir "$folder"
    capture_borrow
else
    borrow_edits 0
fi
for k in 0 1 2 3 4 5; do observe_saved "$k"; done
"$S1_BORROW" array "$job" 6 >"$job/cases"
certificate_sources
closed_graph
if (( linked )); then
    certificate_reports
    link_sources
    closed_graph
fi
if [[ $save || $save_tags || $replay == 1 ]]; then rebuild; fi
if (( linked )); then
    link_report
    if [[ $emit ]]; then emit_sources; fi
else
    certificate_reports
fi
