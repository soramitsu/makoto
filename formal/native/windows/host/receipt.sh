# Bind the PE, the Windows verifier record and fresh Core executions.
# Loaded after common.sh.
# shellcheck shell=sh disable=SC2016,SC2034,SC2154

# The verified console packages and their obligation counts.
fixtures='pair octet workspace transfer search divrem mask codec fill ledger'
obligations() {
    case $1 in
        pair) echo 20 ;; octet) echo 11 ;; workspace) echo 80 ;; transfer) echo 28 ;; search) echo 53 ;;
        divrem) echo 42 ;; mask) echo 11 ;; codec) echo 52 ;; fill) echo 54 ;; ledger) echo 77 ;;
        *) die "unknown Windows package $1" ;;
    esac
}
fixture_counts() { for name in $fixtures; do printf '%s %s\n' "$name" "$(obligations "$name")"; done; }
package_path() {
    case $1 in
        octet|pair|workspace|escape) printf '%s/fixtures/%s\n' "$win" "$1" ;;
        *) printf '%s/examples/%s\n' "$root" "$1" ;;
    esac
}

# Read the exact text passed to the console contract proofs. DIRECTORY
# receives the ordered rows, a path index and one file for each row.
specifications() {
    spec_dir=$2
    mkdir "$spec_dir"
    check_as "missing or invalid specification files for $1" "$spec_dir/request" core_links \
        request "$1" "$(package_path "$1")"
    jq -c '.files|to_entries|map({key:.value[0],value:.key})|from_entries' "$spec_dir/request" >"$spec_dir/paths"
    spec_count=$(jq '.files|length' "$spec_dir/request")
    spec_index=0
    while [ "$spec_index" -lt "$spec_count" ]; do
        jq -j --argjson i "$spec_index" '.files[$i][1]' "$spec_dir/request" >"$spec_dir/hex"
        unhex "$spec_dir/hex" >"$spec_dir/$spec_index"
        spec_index=$((spec_index+1))
    done
}
# with_specifications DIRECTORY FUNCTION ARGUMENT... appends the files.
with_specifications() {
    spec_dir=$1
    shift
    spec_count=$(jq length "$spec_dir/paths")
    spec_index=0
    while [ "$spec_index" -lt "$spec_count" ]; do
        set -- "$@" "$spec_dir/$spec_index"
        spec_index=$((spec_index+1))
    done
    "$@"
}

# bind_release MODE OUTPUT NAME COUNT ARCH IMAGE OFUDA VERDICT writes
# [core, build]. The verdict keeps its original text, so that the checker
# sees every member of the verifier record.
bind_release() (
    mode=$1 output=$2 name=$3 count=$4 arch=$5 image=$6 raw=$7 verdict=$8
    scratch=$(mktemp -d "$work/bind.XXXXXXXX")
    specifications "$name" "$scratch/spec"
    encode --arg name "$name" --argjson count "$count" --arg arch "$arch" \
        '{paths:.,name:$name,count:$count,arch:$arch}' "$scratch/spec/paths" |
        attach verdict "$verdict" >"$scratch/request"
    with_specifications "$scratch/spec" check "$scratch/result" receipt_checks "$mode" "$scratch/request" "$raw" "$image"
    mv "$scratch/result" "$output"
    rm -rf "$scratch"
)
# Recheck only the sealed source and interface records of a release.
check_seals() (
    scratch=$(mktemp -d "$work/seals.XXXXXXXX")
    specifications "$1" "$scratch/spec"
    encode '{paths:.}' "$scratch/spec/paths" >"$scratch/request"
    with_specifications "$scratch/spec" check "$scratch/result" receipt_checks seals "$scratch/request" "$2"
    rm -rf "$scratch"
)

# interpret KAMOTSU PACKAGE CORE INPUT OUTPUT sets reference_status.
# `run` names the program it interprets on stderr and leaves stdout alone.
# A separate `check` could observe another snapshot of the sources.
#
# The shell reports a signal as 128 plus its number, and octet returns all
# of these values itself. The last message of the interpreter gives the
# status of the program. The checker requires that record and compares it,
# so an interpreter that was stopped is refused.
interpret() {
    reference_status=0
    rm -f "$5" "$5.messages"
    ( cd "$2" && PATH='' KAMOTSU_EVIDENCE_CACHE=off "$1" --message-format json --package "$2" run \
        <"$4" >"$5" 2>"$5.messages" ) || reference_status=$?
    encode -n --arg core "$3" --argjson status "$reference_status" '{core:$core,status:$status}' >"$5.request"
    attempt "$5.checked" receipt_checks reference "$5.request" "$5.messages" || {
        explain
        if [ "$reference_status" -gt 128 ] && [ -f "$5.messages" ]; then cat "$5.messages" >&2; fi
        cat "$5.checked.log" >&2
        exit 1
    }
}

producer_options='--run-id --attempt --commit'
producer_flags='--unsigned'
# Leave the choice between a local and an attested producer to the checker.
check_producer_options() {
    supplied=false
    if [ -n "$1" ]; then supplied=true; fi
    encode -n --argjson inputs "$supplied" --argjson unsigned "$has_unsigned" \
        --argjson run "$has_run_id" --arg run_id "$opt_run_id" \
        --argjson try "$has_attempt" --arg attempt "$opt_attempt" \
        --argjson pin "$has_commit" --arg commit "$opt_commit" \
        '{inputs:$inputs,unsigned:$unsigned,run_id:(if $run then $run_id else null end),
          attempt:(if $try then $attempt else null end),commit:(if $pin then $commit else null end)}' >"$work/producer"
    if ! attempt "$work/producer.ok" build_identity arguments "$work/producer"; then
        refuse_usage "$(head -n 1 "$work/producer.ok.log")"
    fi
    [ "$(cat "$work/producer.ok")" = ok ] || refuse_usage 'invalid Windows producer arguments'
}

# verify_inputs OUTPUT DIRECTORY ARCH writes the attested producer and the
# manifest digest. Every input must match the regenerated manifest before
# gh is asked about its signature.
verify_inputs() {
    encode -n --arg arch "$3" --arg run_id "$opt_run_id" --arg attempt "$opt_attempt" --arg commit "$opt_commit" \
        '{arch:$arch,run_id:$run_id,attempt:$attempt,commit:$commit}' >"$1.request"
    check "$1.build" build_identity identity "$1.request"
    encode . "$1.build" >"$1.canonical"
    check "$1.manifest" build_identity directory "$1.canonical" "$2"
    verify_attestation "$1.digest" "$2/provenance.json" "$1.manifest"
    jq -c --rawfile digest "$1.digest" '.+{manifest_sha256:$digest}' "$1.build" >"$1"
}
# verify_attestation OUTPUT FILE EXPECTED
verify_attestation() {
    present "$2"
    signed_path=$(realpath "$2")
    encode -n --arg name "${2##*/}" --arg path "$(host_path "$signed_path")" --arg run_id "$opt_run_id" \
        --arg attempt "$opt_attempt" --arg commit "$opt_commit" \
        '{name:$name,path:$path,run_id:$run_id,attempt:$attempt,commit:$commit}' >"$1.request"
    check "$1.command" build_identity command "$1.request" "$2" "$3"
    # The checker fixed every argument except the path of the manifest.
    (
        words=$(jq -r '@sh' "$1.command") || exit 1
        eval "set -- $words"
        status=0
        "$@" || status=$?
        [ "$status" = 0 ] || die "gh attestation verify returned exit status $status"
    ) >"$1.verified"
    check "$1" build_identity check "$1.request" "$3" "$1.verified"
}
# producer OUTPUT DIRECTORY ARCH records an unsigned export explicitly.
producer() {
    if $has_unsigned; then printf '{"unsigned":true}' >"$1"; else verify_inputs "$1" "$2" "$3"; fi
}

# The shared Core programs and their projections into Lean terms.
core_plan() { check "$1" projection --plan "$2"; }
# read_core OUTPUT ARCHIVE ENTRIES NAME
read_core() { check "$1" projection --read "$4" "$3" "$2/core"; }
# core_programs OUTPUT ARCHIVE ENTRIES reader|writer
core_programs() { check "$1" projection --programs "$4" "$3" "$2/core"; }

# core_links export COMPILER ARCHIVE ENTRIES | check ARCHIVE ENTRIES PEER
core_links() {
    links_mode=$1
    shift
    linked='core_links projection'
    if [ "$links_mode" = check ]; then linked="$linked core_sources write_sources"; fi
    for package in $linked; do
        locate "$package"
        case $package in
            core_links) MAKOTO_CORE_LINKS=$checker ;;
            projection) MAKOTO_PROJECTION=$checker ;;
            core_sources) MAKOTO_CORE_SOURCES=$checker ;;
            write_sources) MAKOTO_WRITE_SOURCES=$checker ;;
        esac
    done
    export MAKOTO_CORE_LINKS MAKOTO_PROJECTION
    if [ "$links_mode" = check ]; then export MAKOTO_CORE_SOURCES MAKOTO_WRITE_SOURCES; fi
    sh "$win/core_links/links.sh" "$links_mode" "$@" 2>"$work/links.log" || { cat "$work/links.log" >&2; exit 1; }
}

# check_proof_log STAGE NAME LOG compares an ordered list of dependencies.
check_proof_log() (
    scratch=$(mktemp -d "$work/transcript.XXXXXXXX")
    lines "$3" >"$scratch/log"
    encode -n --arg stage "$1" --arg name "$2" --slurpfile log "$scratch/log" \
        '{mode:"transcript",stage:$stage,name:$name,log:$log[0]}' >"$scratch/request"
    stage=$1
    if [ "$stage" = core ]; then stage=Core; fi
    check_as "unexpected $stage proof dependencies for $2" "$scratch/result" core_sources "$scratch/request"
    rm -rf "$scratch"
)
# proof_source OUTPUT contract|release NAME CORE
proof_source() (
    scratch=$(mktemp -d "$work/source.XXXXXXXX")
    specifications "$3" "$scratch/spec"
    encode --arg mode "$2" --arg name "$3" '{mode:$mode,name:$name,files}' "$scratch/spec/request" >"$scratch/request"
    set -- "$1" "$2" "$4"
    if [ "$2" = release ]; then set -- "$@" "$win/core_sources/Release.lean.in"; fi
    output=$1 raw=$3
    shift 3
    check "$output" core_sources "$scratch/request" "$raw" "$win/core_sources/Contract.lean.in" "$@"
    rm -rf "$scratch"
)
