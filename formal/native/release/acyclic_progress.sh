#!/usr/bin/env bash
# Rebuild the linked reader or writer obligations from a private image.
# Publish the proof modules and receipt together after replay.
set -euo pipefail
usage() {
    echo 'usage: acyclic_progress.sh --image IMAGE --core CORE --out OUT --control BOUNDS'
    echo '       --readers DIR --fixtures DIR --domains DIR [--library DIR ...]'
    echo '    or --leaf-domains --readers DIR --prefix DIR --utf8 DIR --vector DIR --scalar DIR'
    echo '    or --writers --bulk DIR --acyclic DIR --utf8 DIR --vector DIR --scalar DIR'
    echo '       [--normal DIR --reload DIR --unit DIR]'
}
bad() { usage >&2; exit 2; }
if [[ $# == 0 ]]; then bad; fi
if [[ $# == 1 && ( $1 == -h || $1 == --help ) ]]; then usage; exit 0; fi
native=$(cd "$(dirname "$0")/.." && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/acyclic-progress.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
work=$(cd "$work" && pwd -P)
# shellcheck source=formal/native/release/literal_tools.sh
. "$native/release/literal_tools.sh"
dir() { (cd "$1" && pwd -P); }
# Preserve the order of repeated library directories on the Lean path.
options=()
libraries=()
mode=readers
while [[ $# -gt 0 ]]; do
    case $1 in
        --library) shift; [[ $# -gt 0 && -n $1 && $1 != --* ]] || bad; libraries+=("$1") ;;
        --library=*) [[ -n ${1#*=} ]] || bad; libraries+=("${1#*=}") ;;
        --writers) mode=writers; options+=("$1") ;;
        *) options+=("$1") ;;
    esac
    shift
done
[[ ${#options[@]} -gt 0 ]] || bad
if [[ $mode == writers ]]; then
    ranks=${MAKOTO_WRITER_RANKS:-$(literal_build release/writer_ranks)}
else
    ranks=${MAKOTO_READER_RANKS:-$(literal_build release/reader_ranks)}
fi
"$ranks" --options "${options[@]}" >"$work/options" || bad
args=()
while IFS= read -r -d '' value; do args+=("$value"); done <"$work/options"
set -- "${args[@]}"
if [[ $mode == readers ]]; then mode=$1; shift; fi
if [[ $mode != compose && ${#libraries[@]} != 0 ]]; then bad; fi
reader=${MAKOTO_IMAGE_READER:-$(literal_build image)}
cp "$1" "$work/image"
cp "$2" "$work/core"
out=$3
control=$(dir "$4")
"$reader" index "$work/image" >"$work/index"
"$reader" ranges "$work/image" "$work/core" >"$work/ranges"
"$reader" linkage "$work/image" >"$work/links"
stage=$work/compiled
mkdir "$stage"
compile() {
    sh "$release/guard_observer/compile.sh" "$stage/$1.lean" "$stage" "$search" >&2
}
publish() {
    mkdir -p "$out"
    cp -R "$stage/." "$out/"
    mv "$work/report" "$out/$report"
}

if [[ $mode != writers ]]; then
    readers=$(dir "$5")
    cp "$readers/domains.json" "$work/readers.json"
    pkg=$release/reader_ranks
    if [[ $mode == leaf ]]; then
        prefix=$(dir "$6")
        utf=$(dir "$7")
        vector=$(dir "$8")
        scalar=$(dir "$9")
        cp "$utf/utf8-complete.json" "$prefix/"{ScalarProgress.lean,problem.cnf,refutation.lrat} "$work/"
        claims=${MAKOTO_SLOT_CLAIMS:-$(literal_build release/slot_claims)}
        "$ranks" --plan "$work" >"$work/plan"
        # The independent Core interpreter only supplies path terms.
        "${PYTHON:-python3}" -IB "$native/core_verify.py" --observe-scalars progress \
            "$work/image" "$work/core" "$work/plan" "$work"
        mv "$work/$(jq -er '.[0][1]' "$work/plan")" "$work/trace"
        "$ranks" --trace "$work" >"$work/prefix-trace"
        "$claims" --finish "$work/prefix-trace" "$work/prefix-body" >"$work/scalar"
        "$ranks" --leaf "$work" >"$work/request"
        "$ranks" domains "$work/request" "$work/ScalarProgress.lean" "$pkg/Prefix.lean.inc" \
            "$work/code" "$release/acyclic_progress_domains.lean.inc" "$pkg/Domain.lean.inc" \
            "$native/core_axioms.lean.inc" >"$work/rank"
        jq -ejr '.[0]' "$work/rank" >"$stage/AcyclicDomains.lean"
        (
            cd "$formal"
            export LEAN_PATH="$stage:$control:$readers:$prefix:$utf:$vector:$scalar"
            lean -DwarningAsError=true -R "$stage" -o "$stage/AcyclicDomains.olean" \
                "$stage/AcyclicDomains.lean" >"$stage/axiom-audit.log" 2>&1 ||
                { cat "$stage/axiom-audit.log" >&2; exit 1; }
            leanchecker AcyclicDomains >&2
        )
        literal_rup "$work"
        "$ranks" --publish-leaf "$work" >"$work/report"
        report=acyclic-domains.json
        publish
        jq -er '"Verified \(.prefix_sites | length) linked prefix handoffs and the UTF-8 reader handoff"' "$out/$report"
        exit 0
    fi

    fixtures=$(dir "$6")
    domains=$(dir "$7")
    cp "$fixtures/domains.json" "$work/fixtures.json"
    cp "$domains/"{acyclic-domains.json,AcyclicDomains.lean} "$control/"{bounds.json,ControlBounds.lean} "$work/"
    "$ranks" --bind "$work" >"$work/request"
    "$ranks" compose "$work/request" "$work/code" "$pkg/Composed.lean.inc" >"$work/rank"
    { echo 'import ControlBounds'; cat "$release/acyclic_progress.lean.inc"; } >"$stage/Acyclic.lean"
    jq -ejr '.[0]' "$work/rank" >"$stage/AcyclicImage.lean"
    search="$stage:$control"
    compile Acyclic
    compile AcyclicImage
    search="$stage:$domains:$control:$readers:$fixtures"
    if [[ ${#libraries[@]} -gt 0 ]]; then
        for library in "${libraries[@]}"; do search="$search:$(dir "$library")"; done
    fi
    { echo 'import AcyclicImage'; echo 'import AcyclicDomains'; cat "$release/acyclic_progress_complete.lean.inc"; } \
        >"$stage/AcyclicComplete.lean"
    compile AcyclicComplete
    export MAKOTO_IMAGE_READER=$reader
    sh "$release/control_bounds.sh" --mode prefix --control "$control" --image "$work/image" \
        --core "$work/core" --out "$stage/prefix" >&2
    search="$stage/prefix:$search"
    { echo 'import AcyclicComplete'; echo 'import PrefixControl'; cat "$release/acyclic_progress_kernel.lean.inc"; } \
        >"$stage/AcyclicKernel.lean"
    compile AcyclicKernel
    "$ranks" --publish "$work" >"$work/report"
    report=acyclic-progress.json
    publish
    jq -er '"\(.entries | length) Core return bounds, \(.handoffs | length) linked handoffs"' "$out/$report"
    exit 0
fi

bulk=$(dir "$5")
acyclic=$(dir "$6")
utf=$(dir "$7")
vector=$(dir "$8")
scalar=$(dir "$9")
cp "$bulk/bulk-progress.json" "$work/"
cp "$utf/utf8-complete.json" "$work/"
cp "$acyclic/acyclic-progress.json" "$work/"
search="$stage:$bulk:$utf:$vector:$scalar:$control:$acyclic"
if [[ $# == 12 ]]; then
    normal=$(dir "${10}")
    reload=$(dir "${11}")
    unit=$(dir "${12}")
    search="$search:$normal:$reload:$unit"
    "$ranks" --prepare "$work" "$normal" >"$work/request"
else
    "$ranks" --prepare "$work" >"$work/request"
fi
"$ranks" "$work/request" "$work/code" "$release/writer_ranks/Image.lean.inc" \
    "$work/extra" >"$work/rank"
if [[ $# == 12 ]]; then
    branches=${MAKOTO_WRITER_BRANCHES:-$(literal_build release/writer_branches)}
    "$ranks" --branches "$work" >"$work/sites"
    jq -ejr '.[0]' "$work/rank" >"$work/image-template"
    "$branches" "$work/sites" "$work/guard-bodies" "$work/image-template" \
        "$release/writer_progress.lean.inc" "$release/writer_progress_guards.lean.inc" \
        "$release/writer_branches/"{Extra,Joined,Normal,Return}.lean.inc >"$work/joins"
    jq -ejr '.[0]' "$work/joins" >"$stage/WriterFixtureImage.lean"
    jq -ejr '.[1]' "$work/joins" >"$stage/WriterFixtureRank.lean"
    jq -ejr '.[2]' "$work/joins" >"$stage/WriterFixtures.lean"
    compile WriterFixtureImage
    compile WriterFixtureRank
    compile WriterFixtures
    report=writer-fixtures.json
    label='normal guarded fixture returns'
    "$ranks" --publish "$work" "$stage" >"$work/report"
else
    jq -ejr '.[0]' "$work/rank" >"$stage/WriterImage.lean"
    cp "$release/writer_progress.lean.inc" "$stage/WriterComplete.lean"
    compile WriterImage
    compile WriterComplete
    report=writer-progress.json
    label='complete writer entry bounds'
    "$ranks" --publish "$work" "$stage" "$release/writer_progress.lean.inc" >"$work/report"
fi
publish
printf '%s %s\n' "$(jq -er '.entries | length' "$out/$report")" "$label"
