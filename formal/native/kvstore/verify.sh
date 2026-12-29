#!/usr/bin/env bash
# Process host for the Makoto store audit. Only the matching verifier,
# compiler, local checkers, Xcode and Lean are executed. The store image
# and the four private edits are always data.
set -euo pipefail
usage() {
    echo "usage: verify.sh --package DIR --kamotsu FILE --ofuda FILE --traces FILE [--mutations] [--lean [--export-proofs DIR]] [--report FILE]"
}
die() { echo "$*" >&2; exit 1; }
package='' verifier='' ofuda='' traces='' report='' proofs=''
lean=no mutations=no
while (($#)); do
    case "$1" in
        --mutations) mutations=yes; shift ;;
        --lean) lean=yes; shift ;;
        --help|-h) usage; exit 0 ;;
        --package|--kamotsu|--ofuda|--traces|--report|--export-proofs)
            if [[ $# -lt 2 || -z "$2" ]]; then usage >&2; exit 2; fi
            case "$1" in
                --package) package=$2 ;;
                --kamotsu) verifier=$2 ;;
                --ofuda) ofuda=$2 ;;
                --traces) traces=$2 ;;
                --report) report=$2 ;;
                --export-proofs) proofs=$2 ;;
            esac
            shift 2 ;;
        *) usage >&2; exit 2 ;;
    esac
done
if [[ -z "$package" || -z "$verifier" || -z "$ofuda" || -z "$traces" ]]; then usage >&2; exit 2; fi
if [[ -n "$proofs" && ( $lean != yes || -e "$proofs" || -L "$proofs" ) ]]; then
    echo '--export-proofs requires --lean and a new directory' >&2
    exit 2
fi
if [[ -n "$report" && ( -e "$report" || -L "$report" ) ]]; then
    echo '--report requires a new file' >&2
    exit 2
fi

here=$(cd -- "$(dirname "$0")" && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/kvstore-arm64.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
work=$(cd -- "$work" && pwd -P)
package=$(cd -- "$package" && pwd -P)
[[ "$ofuda" = /* ]] || ofuda=$PWD/$ofuda
[[ "$verifier" = /* ]] || verifier=$PWD/$verifier
executable=${ofuda%.*}
cp "$ofuda" "$work/certificate"
cp "$executable" "$work/kvstore"
cp "$traces" "$work/traces"
# Bind the captured bytes to this invocation, even if the input paths
# change during verification. The executable is never launched here.
PATH=/usr/bin:/bin:/usr/sbin:/sbin KAMOTSU_EVIDENCE_CACHE=off \
    "$verifier" --message-format json --package "$package" verify --unreviewed \
    --policy "$package/Kotowari.toml" "$ofuda" "$executable" >"$work/verify.log" 2>&1 ||
    { cat "$work/verify.log" >&2; exit 1; }

# Build only local sources, in disposable packages outside the inputs.
bin=$work/bin
mkdir "$bin"
build() {
    local src=$1 name
    name=$(basename "$src")
    mkdir "$work/$name"
    cp -R "$src/Kamotsu.toml" "$src/src" "$work/$name/"
    "${KAMOTSU:-kamotsu}" --package "$work/$name" build >&2
    cp "$work/$name/target/debug/$name" "$bin/"
}
build "$here/store_audit"
audit() { "$bin/store_audit" "$@"; }
audit receipt "$work/certificate" "$work/kvstore" "$work/verify.log" >"$work/binding"
build "$here/read_audit"
"$bin/read_audit" runs >"$work/runs"
audit traces "$work/binding" "$work/runs" "$work/traces" >"$work/series"
build "$here/../image"
build "$here/listing"
build "$here/simulator"
build "$here/ownership"
if [[ $mutations = yes ]]; then build "$here/read_controls"; fi
if [[ $lean = yes ]]; then build "$here/history_audit"; fi

# Capture Xcode output for precisely the bytes consumed by the simulator.
inspect() {
    local image=$1 result=$2
    cp "$image" "$work/observed"
    "$bin/image" layout "$work/observed" >"$work/layout"
    /usr/bin/xcrun dyld_info -fixups "$image" >"$work/fixups"
    /usr/bin/xcrun llvm-objdump --disassemble "$image" >"$work/instructions"
    cmp "$image" "$work/observed"
    "$bin/listing" "$image" "$work/layout" "$work/fixups" "$work/instructions" >"$result"
}

inspect "$work/kvstore" "$work/listed"
# Keep output separate until both independent readers accept every run.
{
    printf '['
    for i in {0..28}; do
        run=$work/run-$i
        "$bin/simulator" "$work/kvstore" "$work/listed" "$i" >"$run"
        audit reads "$work/listed" "$run" "$i" >"$work/reads"
        audit drops "$work/listed" "$run" "$i" >"$work/drops-$i"
        if ((i)); then printf ','; fi
        printf '['
        cat "$run"
        printf ','
        "$bin/read_audit" reads "$work/reads"
        printf ','
        "$bin/ownership" "$work/drops-$i"
        printf ']'
    done
    printf ']'
} >"$work/observations"
audit combine "$work/listed" "$work/series" "$work/observations" >"$work/simulation"

modules=(DropCode DropMemory DropMachine DropExecution DropSafety DropImage DropCallers DetachedChain StackStore DropDetach)
if [[ $lean = yes ]]; then
    audit sites "$work/listed" >"$work/sites"
    "$bin/read_audit" sites "$work/sites" "$work/kvstore" "$here/ReadSites.lean.inc" >"$work/read-proof"
    audit body "$work/read-proof" >"$work/ReadSites.lean"
    audit history "$work/listed" >"$work/edges"
    audit get "$work/simulation" '["runs"]' >"$work/histories"
    "$bin/history_audit" "$work/edges" "$work/kvstore" "$work/histories" \
        "$here/DropImage.lean.inc" "$here/DropCallers.lean.inc" "$here/DropDetach.lean.inc" >"$work/history"
    mkdir -p "$work/audit/NativeProof"
    cp "$here/../../lean/audit/NativeProof/AxiomCheck.lean" "$work/audit/NativeProof/"
    for name in "${modules[@]}"; do
        case "$name" in
            DropImage|DropCallers|DropDetach)
                audit text "$work/history" "[\"generated\",\"$name\"]" >"$work/$name.lean" ;;
            *) cp "$here/$name.lean.inc" "$work/$name.lean" ;;
        esac
    done
    (
        cd "$work"
        export LEAN_PATH="$work${LEAN_PATH:+:$LEAN_PATH}"
        for name in audit/NativeProof/AxiomCheck ReadSites; do
            lean -DautoImplicit=false -DwarningAsError=true -o "$name.olean" "$name.lean"
        done
        leanchecker ReadSites
        export LEAN_PATH=$work
        for name in "${modules[@]}"; do
            lean -DautoImplicit=false -DwarningAsError=true -DmaxRecDepth=4096 -o "$name.olean" "$name.lean"
            leanchecker "$name"
        done
    )
fi

# A control needs a normal checker refusal. A crash, launch failure or
# unexpected diagnostic does not count as a successful negative test.
reject() {
    local reason=$1 rc=0
    shift
    "$@" >"$work/rejected" 2>"$work/reason" || rc=$?
    if [[ $rc != 1 || -s "$work/rejected" ]] || ! grep -Fq -- "$reason" "$work/reason"; then
        cat "$work/reason" >&2
        die "expected rejection containing $reason"
    fi
}
if [[ $mutations = yes ]]; then
    "$bin/read_controls" traces "$work/series" >"$work/changed-traces"
    for i in {0..9}; do
        audit text "$work/changed-traces" "[$i,1]" >"$work/edited"
        reject 'invalid store audit inputs' "$bin/store_audit" traces "$work/binding" "$work/runs" "$work/edited"
    done
    audit edits "$work/listed" >"$work/places"
    {
        printf '['
        for i in {0..3}; do
            "$bin/read_controls" "$i" "$work/places" "$work/kvstore" >"$work/edit"
            IFS= read -r failure <"$work/edit"
            if [[ "$failure" = null ]]; then failure=0; fi
            tail -n +2 "$work/edit" >"$work/changed"
            inspect "$work/changed" "$work/changed-listing"
            "$bin/simulator" "$work/changed" "$work/changed-listing" "$failure" >"$work/changed-run"
            audit reads "$work/changed-listing" "$work/changed-run" "$failure" >"$work/changed-reads"
            reject 'invalid linked read observation or text section' "$bin/read_audit" reads "$work/changed-reads"
            if ((i)); then printf ','; fi
            audit outcome "$work/changed-run"
        done
        printf ']'
    } >"$work/outcomes"
    "$bin/read_controls" check "$work/series" "$work/outcomes" >"$work/image-labels"
    for failure in 21 15 7 0; do
        "$bin/simulator" "$work/kvstore" "$work/listed" "$failure" >"$work/repeated"
        cmp "$work/run-$failure" "$work/repeated"
        cases=$work/cases-$failure
        "$bin/ownership" "$work/drops-$failure" controls >"$cases"
        case "$failure" in 21) count=16 ;; 0) count=2 ;; *) count=1 ;; esac
        for ((i=0; i<count; i++)); do
            reason=$(audit text "$cases" "[$i,1]")
            [[ -n "$reason" ]] || die 'missing expected diagnostic'
            audit get "$cases" "[$i,2]" >"$work/edited"
            reject "$reason" "$bin/ownership" "$work/edited"
        done
    done
    audit labels "$work/changed-traces" "$work/image-labels" "$work/cases-21" \
        "$work/cases-15" "$work/cases-7" "$work/cases-0" >"$work/labels"
else
    printf '[]' >"$work/labels"
fi

args=("$work/simulation" "$work/binding" "$work/traces" "$work/labels")
if [[ $lean = yes ]]; then
    args+=("$work/read-proof" "$work/history")
    for name in "${modules[@]}"; do args+=("$work/$name.lean"); done
    audit report-lean "${args[@]}" >"$work/result"
else
    audit report "${args[@]}" >"$work/result"
fi
audit summary "$work/result" >"$work/summary"
if [[ -n "$proofs" ]]; then
    mkdir -- "$proofs"
    mkdir -p "$proofs/audit/NativeProof"
    cp "$work/audit/NativeProof/AxiomCheck.lean" "$proofs/audit/NativeProof/"
    cp "$work"/*.lean "$proofs/"
fi
if [[ -n "$report" ]]; then
    (set -C; cat "$work/result" >"$report")
fi
cat "$work/summary"
