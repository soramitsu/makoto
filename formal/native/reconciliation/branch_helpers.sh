#!/bin/sh
# Qualify the pinned ARM branch helpers and check the branch-type mismatch.
# With --portable, check the source readers on generated inputs. Set
# MAKOTO_TEST_CORRESPONDENCE to include an archived correspondence.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
usage() {
    echo 'usage: branch_helpers.sh --portable'
    echo '       branch_helpers.sh --replay --bundle DIR (--sources-only | --lean-bin DIR [--jobs 1..20]'
    echo '         [--trusted-objects DIR])'
    echo '       branch_helpers.sh --bundle DIR --old DIR --new DIR --snapshot FILE --runtime DIR --gmp DIR'
    echo '         --memory FILE --out FILE --lean-bin DIR [--jobs 1..20] [--controls] [--trusted-objects DIR]'
}
refuse() { usage >&2; echo "branch_helpers.sh: error: $1" >&2; exit 2; }
portable='' replay='' sources='' controls='' jobs=1
bundle='' old='' new='' snapshot='' runtime='' gmp='' memory='' out='' tools='' objects=''
while [ "$#" -gt 0 ]; do
    case $1 in
        --help|-h) usage; exit 0 ;;
        --portable) portable=1; shift; continue ;;
        --replay) replay=1; shift; continue ;;
        --sources-only) sources=1; shift; continue ;;
        --controls) controls=1; shift; continue ;;
    esac
    [ "$#" -ge 2 ] || refuse "unexpected argument $1"
    case $1 in
        --bundle) bundle=$2 ;; --old) old=$2 ;; --new) new=$2 ;; --snapshot) snapshot=$2 ;;
        --runtime) runtime=$2 ;; --gmp) gmp=$2 ;; --memory) memory=$2 ;; --out) out=$2 ;;
        --lean-bin) tools=$2 ;; --trusted-objects) objects=$2 ;;
        --jobs)
            case $2 in [1-9]|1[0-9]|20) jobs=$2 ;; *) refuse '--jobs takes a number from 1 to 20' ;; esac ;;
        *) refuse "unexpected argument $1" ;;
    esac
    shift 2
done
. "$here/proof_host.sh"
. "$here/branch_host.sh"
. "$here/model_probe.sh"

# rejected COMMAND... holds when a reader refuses its input.
rejected() {
    branch_refused "$@"
    if [ "$outcome" = 0 ]; then echo false; else echo true; fi
}

# native MODE FILE... writes nothing and passes a refusal on.
native() {
    mode=$1
    shift
    proof_call "$work/tmp/reply" branch_tables "$mode" "$@"
}

observe_portable() {
    # Find every reader first. A missing tool must not pass for a refusal.
    for name in branch_tables branch_routes branch_trials body_syntax; do proof_reader "$name"; done
    proof_call "$work/plan" branch_tables plan
    jq -acS '.[0]' "$work/plan" >"$work/configs"
    proof_call "$work/tops" branch_routes tops "$work/configs"
    echo '[]' >"$work/outcomes"
    count=$(jq '.[1] | length' "$work/plan")
    i=0
    while [ "$i" -lt "$count" ]; do
        jq -acS "[.[1][$i]]" "$work/plan" >"$work/request"
        proof_call "$work/scenario" branch_trials scenarios "$work/request"
        jq -ac --slurpfile v "$work/scenario" '. + $v' "$work/outcomes" >"$work/next"
        mv "$work/next" "$work/outcomes"
        i=$((i+1))
    done
    # Read each hint body with the shared grammar. A refused body is null.
    echo '[]' >"$work/events"
    count=$(jq '.[2] | length' "$work/plan")
    i=0
    while [ "$i" -lt "$count" ]; do
        jq -j "\"function Hint_Branch hint = { \" + .[2][$i] + \" }\"" "$work/plan" >"$work/body"
        echo null >"$work/event"
        branch_refused hint_event
        if [ "$outcome" = 0 ]; then cp "$work/hint" "$work/event"; fi
        jq -ac --slurpfile v "$work/event" '. + $v' "$work/events" >"$work/next"
        mv "$work/next" "$work/events"
        i=$((i+1))
    done
    jq -j --slurpfile m "$work/manifest" '$m[0][1].Hint_Branch[1] + "\n{ " + .[3] + " }"' "$work/plan" >"$work/jump"
    missing=$(rejected branch_parse Hint_Branch c "$work/jump" "$work/parsed")
    jq -j '.[4]' "$work/plan" >"$work/short"
    truncated=$(rejected proof_call "$work/reply" branch_trials aligned "$work/short")
    echo null >"$work/archive"
    if [ -n "${MAKOTO_TEST_CORRESPONDENCE:-}" ]; then observe_archive "$MAKOTO_TEST_CORRESPONDENCE"; fi
    jq -acSn --slurpfile tops "$work/tops" --slurpfile outcomes "$work/outcomes" --slurpfile events "$work/events" \
        --argjson missing "$missing" --argjson truncated "$truncated" --slurpfile archive "$work/archive" \
        '[$tops[0], $outcomes[0], $events[0], $missing, $truncated, $archive[0]]' >"$work/facts"
    proof_call "$work/answer" branch_tables controls "$work/facts"
    cat "$work/answer"
}

hint_event() {
    branch_parse Hint_Branch sail "$work/body" "$work/parsed"
    jq -acS '[["Hint_Branch"] + .]' "$work/parsed" >"$work/hint-rows"
    proof_call "$work/hint" branch_routes hint "$work/hint-rows"
}

observe_archive() {
    branch_inputs "$1"
    branch_verify "$1/all-reports.json" "$work/prior/base"
    folder=$1/arm64/memory
    branch_memory "$folder/memory-calls.json" "$work/prior/full" "$work/prior/memory"
    report=$1/arm64/branches.json
    jq -acS .models "$report" >"$work/models"
    branch_models "$work/models" "$work/branch"
    jq -acS .sources "$report" >"$work/saved"
    branch_canonical "$work/branch" "$work/current"
    cmp -s "$work/saved" "$work/current" || proof_die 'changed branch module'
    jq -acS .probes "$report" >"$work/probes"
    native probe "$work/probes"
    jq -acS .reports "$report" >"$work/logs"
    branch_extension "$work/logs" "$folder/memory-reports.json"
    jq -acS '.snapshot.prefix_mask = 0' "$work/probes" >"$work/changed-probe"
    jq -acS '.BranchExecution |= gsub("combined"; "fake")' "$work/logs" >"$work/changed-logs"
    proof_call "$work/scenarios" branch_trials scenarios "$work/prior/requests"
    jq -ej .SailPiece00 "$work/prior/full" >"$work/piece"
    proof_call "$work/entry" branch_trials entry "$work/prior/requests" "$work/piece"
    size=$(($(wc -c <"$work/entry")))
    probe=$(rejected native probe "$work/changed-probe")
    logs=$(rejected native reports "$work/changed-logs")
    jq -acn --slurpfile r "$report" --slurpfile m "$work/prior/memory" --slurpfile s "$work/scenarios" \
        "[(\$r[0].controls | length), (\$m[0] | length), (\$s[0] | length), $size, $probe, $logs]" >"$work/archive"
}

# The false equality of two different machines has to fail in the kernel.
false_identity() {
    printf '%s\n' 'import BranchObserved' 'open NiuePay.BranchHelper' \
        'example : original = recent := by decide +kernel' >"$1/FalseBranch.lean"
    if (cd "$1" && LEAN_PATH="$1${2:+:$2}" "$lean/lean" -j1 FalseBranch.lean) >"$work/tmp/false" 2>&1 ||
        ! grep -Fq 'is false' "$work/tmp/false"; then
        echo 'failed equality control' >&2
        tail -c 500 "$work/tmp/false" >&2
        exit 1
    fi
}

# qualify BRANCH_MODULES OUTPUT
# Check the branch modules over the memory extension. MemoryCallsControls
# is a separate negative control and may stay unreachable.
qualify() {
    branch_join "$work/tmp/files" "$work/prior/full" "$work/prior/memory" "$1"
    branch_closure "$work/tmp/files" BranchExecution "$work/tmp/reached"
    jq -en --slurpfile f "$work/tmp/files" --slurpfile r "$work/tmp/reached" \
        '($f[0] | keys) - $r[0] == ["MemoryCallsControls"]' >/dev/null || proof_die 'unused proof source'
    folder=$work/proof
    cache=''
    if [ -n "$objects" ]; then
        cache=$(CDPATH='' cd -- "$objects" && pwd -P) || exit 1
        branch_cached "$work/prior/full" "$cache"
        branch_file "$work/previous" "$bundle/all-reports.json" 8388608 'bad reports'
        jq -en --slurpfile p "$work/previous" --slurpfile f "$work/prior/full" '($p[0] | keys) == ($f[0] | keys)' \
            >/dev/null || proof_die 'different prior module list'
        branch_verify "$work/previous" "$work/prior/base"
        echo 'Reusing the 809 locally trusted objects. Rechecking both extensions.'
        branch_cold_memory "$folder" "$work/prior/memory" "$cache" "$work/memory-logs"
        cp "$work/memory-logs" "$work/logs"
        for name in $branch_local_modules; do
            jq -ej --arg k "$name" '.[$k]' "$1" >"$folder/$name.lean"
            if ! (
                cd "$folder" || exit 1
                export LEAN_PATH="$folder:$cache" PATH="$lean:$PATH"
                "$lean/lean" -j1 -s262144 -o "$name.olean" "$name.lean" && "$lean/leanchecker" "$name"
            ) >"$work/tmp/log" 2>&1; then
                echo "failed $name" >&2
                tail -c 1600 "$work/tmp/log" >&2
                exit 1
            fi
            jq -ac --arg k "$name" --rawfile v "$work/tmp/log" '.[$k] = $v' "$work/logs" >"$work/tmp/next"
            mv "$work/tmp/next" "$work/logs"
        done
    else
        branch_canonical "$work/tmp/files" "$work/modules"
        branch_replay "$work/modules" "$folder" "$jobs" "$work/logs"
        branch_select "$work/logs" "$work/prior/full" "$work/first"
        branch_verify "$work/first" "$work/prior/base"
        branch_select "$work/logs" "$work/prior/memory" "$work/memory-logs"
    fi
    branch_select "$work/logs" "$1" "$2"
    branch_extension "$2" "$work/memory-logs"
    if [ -n "$controls" ]; then false_identity "$folder" "$cache"; fi
}

# Read the four machines and the digests of their disabled recording paths.
observe_models() {
    branch_snapshot "$snapshot" "$work"
    proof_call "$work/candidate.c" branch_trials aligned "$work/armv9.c"
    branch_pinned "$work/candidate.c" 71682920ade39731d693ad1b66caf32910fc9d2d408e7ba5ca4022e12c6833ed \
        'unexpected C candidate'
    proof_call "$work/prior.json" branch_routes old "$old/v8_base.sail" "$old/stubs.sail" "$old/fetch.sail"
    proof_call "$work/recent.json" branch_routes new "$new/v8_base.sail" "$new/stubs.sail" "$new/fetch.sail"
    echo '{}' >"$work/models"
    echo '{}' >"$work/profiles"
    mkdir "$work/sections"
    for key in prior recent original candidate; do
        case $key in
            prior|recent)
                kind=sail mode=sail
                for i in 0 1 2; do jq -ej ".[$i]" "$work/$key.json" >"$work/tmp/sail$i"; done
                set -- "$work/tmp/sail0" "$work/tmp/sail1" "$work/tmp/sail2" ;;
            original) kind=c mode=generated; set -- "$work/armv9.c" ;;
            candidate) kind=c mode=generated; set -- "$work/candidate.c" ;;
        esac
        proof_call "$work/tmp/profile" branch_routes profile "$kind" "$1"
        jq -ac --arg k "$key" --rawfile v "$work/tmp/profile" '.[$k] = $v' "$work/profiles" >"$work/tmp/next"
        mv "$work/tmp/next" "$work/profiles"
        proof_call "$work/sections/$key" branch_routes extract "$kind" "$@"
        branch_project "$work/sections/$key" "$kind" "$mode" "$work/tmp/model"
        jq -ac --arg k "$key" --slurpfile v "$work/tmp/model" '.[$k] = $v[0]' "$work/models" >"$work/tmp/next"
        mv "$work/tmp/next" "$work/models"
    done
}

# Each edit has to be refused or change the projected machine.
negative() {
    echo '[]' >"$work/controls"
    while IFS='|' read -r key helper before after; do
        jq -acn --arg a "$key" --arg b "$helper" --arg c "$before" --arg d "$after" '[$a, $b, $c, $d]' >"$work/edit"
        jq -e --slurpfile e "$work/edit" '.[$e[0][1]] | split($e[0][2]) | length == 2' "$work/sections/$key" \
            >/dev/null || proof_die "ambiguous mutation $before"
        jq -ac --slurpfile e "$work/edit" '.[$e[0][1]] |= (split($e[0][2]) | join($e[0][3]))' "$work/sections/$key" \
            >"$work/changed"
        kind=sail mode=sail
        case $key in original|candidate) kind=c mode=generated ;; esac
        branch_refused branch_project "$work/changed" "$kind" "$mode" "$work/answer"
        if [ "$outcome" = 0 ]; then
            jq -en --arg k "$key" --slurpfile m "$work/models" --slurpfile a "$work/answer" '$m[0][$k] != $a[0]' \
                >/dev/null || proof_die "undetected mutation $before"
        fi
        jq -ac --slurpfile e "$work/edit" '. + $e' "$work/controls" >"$work/next"
        mv "$work/next" "$work/controls"
    done <<'EDITS'
recent|AddrTop|return(55)|return(56)
recent|AArch64_BranchAddr|SignExtend(|ZeroExtend(
recent|AArch64_BranchAddr|[msbit]|[31]
recent|BranchTo|_PC = target_vaddress|_PC = target
recent|BranchTo|Hint_Branch(branch_type)|Hint_Branch(BranchType_DIR)
recent|Hint_Branch|Branchtypetaken = hint;|
recent|reset|Branchtypetaken|BranchTaken
original|AArch64_BranchAddr|zero_extend(|sign_extend(
original|BranchTo|z__BranchTaken = true|z__BranchTaken = false
original|BranchTo|bool zbranch_taken;|uint64_t zbranch_taken;
original|BranchTo|announce(INT64_C(64)|announce(INT64_C(32)
original|BranchNotTaken|zbranchtaken = false|zbranchtaken = true
original|Hint_Branch|goto cleanup_151892;|goto missing_label;
candidate|Hint_Branch|zBranchtypetaken = zhint;|
EDITS
}

# Run both C prefixes and all instruction cases on the pinned snapshot.
observe_probes() {
    jq -ej .SailPiece00 "$work/prior/full" >"$work/piece" || proof_die 'missing entry state'
    proof_call "$work/requests" branch_trials requests "$work/prior/requests" "$work/piece"
    mkdir "$work/adapter"
    branch_snapshot "$snapshot" "$work/adapter"
    proof_reader sail_snapshot
    "$reader" runtime "$runtime" "$work/adapter" >/dev/null || exit 1
    branch_file "$work/adapter/vector_sail.c" "$here/vector_sail.c" 1048576 'invalid Sail adapter'
    probe_sources snapshot
    while read -r _ name; do
        probe_written "missing Sail runtime $name" "$work/adapter/$name"
    done <"$work/tmp/runtime" || exit 1
    gmp=$(CDPATH='' cd -- "$gmp" && pwd -P)
    proof_call "$work/aligned.c" branch_trials aligned "$work/armv9.c"
    probe_entry "$work/adapter" "$work/armv9.c" "$work/requests" snapshot "$gmp" "$work/first-probe"
    probe_entry "$work/adapter" "$work/aligned.c" "$work/requests" regenerated "$gmp" "$work/second-probe" '' snapshot
    jq -acSn --slurpfile a "$work/first-probe" --slurpfile b "$work/second-probe" '
        def row: .observed + {sha256: .model};
        {snapshot: ($a[0] | row), aligned: ($b[0] | row)}' >"$work/probes"
}

if [ -n "$portable" ]; then
    if [ -n "$replay$sources$controls$bundle$old$new$snapshot$runtime$gmp$memory$out$tools$objects" ]; then
        refuse '--portable takes no other option'
    fi
    proof_start
    # macOS sh can end early with status 0. Only a finished run may succeed.
    finished=
    trap 'status=$?; rm -rf "$work"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
    proof_call "$work/manifest" branch_routes manifest
    observe_portable
    finished=yes
    exit 0
fi
[ -n "$bundle" ] || refuse '--bundle is required'
if [ -n "$replay" ]; then
    if [ -n "$controls$old$new$snapshot$runtime$gmp$out$memory" ]; then
        refuse '--replay takes a correspondence bundle and optional replay settings'
    fi
elif [ -n "$sources" ] || [ -z "$old" ] || [ -z "$new" ] || [ -z "$snapshot" ] || [ -z "$runtime" ] ||
    [ -z "$gmp" ] || [ -z "$out" ] || [ -z "$memory" ]; then
    refuse 'to rebuild supply --old, --new, --snapshot, --runtime, --gmp, --out, --memory'
fi
if [ -z "$sources$tools" ]; then refuse 'supply --lean-bin for replay'; fi
proof_start
finished=
trap 'status=$?; rm -rf "$work"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
if [ -z "$sources" ]; then proof_lean "$tools"; fi
if [ -n "$replay" ]; then
    branch_prior "$bundle"
    echo 'Authenticated 827 source modules and their reports.'
    if [ -n "$sources" ]; then
        echo 'Skipped kernel replay (--sources-only).'
        finished=yes
        exit 0
    fi
    controls=1
    qualify "$work/prior/branch" "$work/branch-logs"
    jq -acSn --slurpfile a "$work/branch-logs" --slurpfile b "$work/prior/branch-logs" '[$a[0], $b[0]]' >"$work/pair"
    native cold "$work/pair"
    echo 'Checked 27 branch conclusions, 48 memory conclusions and the false equality control.'
    finished=yes
    exit 0
fi
branch_inputs "$bundle"
observe_models
branch_models "$work/models" "$work/branch"
echo '[]' >"$work/controls"
if [ -n "$controls" ]; then negative; fi
branch_file "$work/tmp/calls" "$memory" 2097152 'bad memory extension'
branch_memory "$work/tmp/calls" "$work/prior/full" "$work/prior/memory"
observe_probes
native probe "$work/probes"
echo 'Checked both C prefixes and 1,308 cases each.'
qualify "$work/branch" "$work/branch-logs"
if [ -n "$controls" ]; then
    jq -ac '. + ["false-identity"]' "$work/controls" >"$work/next"
    mv "$work/next" "$work/controls"
fi
jq -acSn --slurpfile models "$work/models" --slurpfile profiles "$work/profiles" --slurpfile probes "$work/probes" \
    --slurpfile controls "$work/controls" --slurpfile reports "$work/branch-logs" --slurpfile sources "$work/branch" '
    {models: $models[0], profiles: $profiles[0], probes: $probes[0], controls: $controls[0],
     reports: $reports[0], sources: $sources[0]}' >"$work/report"
(set -C; cat "$work/report" >"$out") 2>/dev/null || proof_die "cannot create $out"
echo 'Checked the projected comparison. Full register equality fails at reset and after step 29.'
finished=yes
