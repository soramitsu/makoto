#!/bin/sh
# Check branch entry steps or the disabled profiling path of a pinned Arm
# model. A fresh run compiles the model and never executes a stored binary.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
usage() {
    echo 'usage: branch_probe.sh --branch-probe --bundle DIR --model FILE --runtime DIR --gmp DIR --out FILE'
    echo '         [--old] [--trusted-object FILE]'
    echo '       branch_probe.sh --branch-profile --model FILE --runtime DIR [--old]'
    echo '         (--gmp DIR --out FILE [--trusted-object FILE] | --check-report FILE)'
}
refuse() { usage >&2; echo "branch_probe.sh: error: $1" >&2; exit 2; }
task='' bundle='' model='' runtime='' gmp='' object='' out='' report='' profile=regenerated
while [ "$#" -gt 0 ]; do
    case $1 in
        --help|-h) usage; exit 0 ;;
        --branch-probe|--branch-profile)
            [ -z "$task" ] || refuse 'choose one task'
            task=${1#--branch-}; shift; continue ;;
        --old) profile=snapshot; shift; continue ;;
    esac
    [ "$#" -ge 2 ] || refuse "unexpected argument $1"
    case $1 in
        --bundle) bundle=$2 ;; --model) model=$2 ;; --runtime) runtime=$2 ;; --gmp) gmp=$2 ;;
        --trusted-object) object=$2 ;; --out) out=$2 ;; --check-report) report=$2 ;;
        *) refuse "unexpected argument $1" ;;
    esac
    shift 2
done
[ -n "$task" ] || refuse 'choose --branch-probe or --branch-profile'
if [ -z "$model" ] || [ -z "$runtime" ]; then refuse '--model and --runtime are required'; fi
if { [ -n "$out" ] && [ -n "$report" ]; } || [ -z "$out$report" ]; then
    refuse 'choose one of --out and --check-report'
fi
if [ -n "$out" ] && { [ -e "$out" ] || [ -z "$gmp" ]; }; then refuse 'provide --gmp and a new report path'; fi
if [ -n "$report" ] && [ -n "$object" ]; then refuse 'object reuse only applies to a fresh run'; fi
if [ "$task" = probe ] && { [ -z "$bundle" ] || [ -z "$out" ]; }; then
    refuse '--branch-probe requires --bundle and --out'
fi
if [ "$task" = profile ] && [ -n "$bundle" ]; then refuse '--bundle belongs to --branch-probe'; fi
. "$here/proof_host.sh"
. "$here/branch_host.sh"
. "$here/model_probe.sh"
proof_start
# macOS sh can end early with status 0. Only a finished run may succeed.
finished=
trap 'status=$?; rm -rf "$work"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
[ -z "$gmp" ] || gmp=$(CDPATH='' cd -- "$gmp" && pwd -P)
folder=$work/model
mkdir "$folder"

# Create the report without replacing a file.
save() {
    branch_answer "$work/tmp/saved" proof_archive pretty "$1"
    (set -C; cat "$work/tmp/saved" >"$out") 2>/dev/null || proof_die "cannot create $out"
}

if [ "$task" = probe ]; then
    branch_inputs "$bundle"
    jq -ej .SailPiece00 "$work/prior/full" >"$work/tmp/piece" || proof_die 'missing entry state'
    proof_call "$work/requests" branch_trials requests "$work/prior/requests" "$work/tmp/piece"
    probe_model "$model" "$work/armv9.c" "$profile"
    probe_runtime "$runtime" "$folder" "$profile"
    proof_call "$folder/arm_snapshot.h" sail_snapshot header "$work/armv9.c"
    cp "$here/vector_sail.c" "$folder/vector_sail.c"
    probe_entry "$folder" "$work/armv9.c" "$work/requests" "$profile" "$gmp" "$work/report" "$object"
    save "$work/report"
    jq .observed "$work/report" >"$work/tmp/shown"
    identity=$(jq -r .model "$work/report")
    text=$(probe_text "$work/tmp/observed")
    echo "$identity $text"
    finished=yes
    exit 0
fi

mode=current
[ "$profile" = regenerated ] || mode=snapshot
probe_model "$model" "$work/armv9.c" "$profile"
probe_runtime "$runtime" "$folder" "$profile"
proof_call "$work/tmp/reply" branch_trials profile-runtime "$folder/sail.c"
proof_call "$folder/kind.h" branch_trials profile-header "$work/armv9.c"
proof_call "$folder/arm_snapshot.h" sail_snapshot header "$work/armv9.c"
for name in vector_sail.c branch_profile_probe.c; do
    branch_file "$folder/$name" "$here/$name" 1048576 "missing $name"
done
echo '{}' >"$work/sources"
for path in "$folder"/*; do
    pin=$(probe_digest "$path")
    jq -c --arg k "${path##*/}" --arg v "$pin" '.[$k] = $v' "$work/sources" >"$work/tmp/next"
    mv "$work/tmp/next" "$work/sources"
done
pin=$(probe_digest "$work/armv9.c")
jq -acS --arg model "$pin" '{model: $model, sources: .}' "$work/sources" \
    >"$work/inputs"
if [ -n "$report" ]; then
    branch_file "$work/report" "$report" 1048576 'bad report'
    proof_call "$work/tmp/reply" branch_trials "profile-$mode" "$work/inputs" "$work/report"
    jq .observed "$work/report" >"$work/tmp/shown"
    text=$(probe_text "$work/tmp/shown")
    echo "Checked $text"
    finished=yes
    exit 0
fi
probe_object "$folder" "$work/armv9.c" "$gmp" "$object"
probe_link "$folder" "$gmp" profile-probe branch_profile_probe.c
(cd "$folder" && ./profile-probe >"$work/tmp/observed") || exit 1
probe_written 'the profiling probe printed nothing' "$work/tmp/observed"
proof_call "$work/tmp/shown" branch_trials "observed-$mode" "$work/tmp/observed"
trusted=false
[ -z "$object" ] || trusted=true
pin=$(probe_digest "$folder/armv9.o")
jq --slurpfile observed "$work/tmp/shown" --argjson trusted "$trusted" --arg object "$pin" \
    '. + {observed: $observed[0], trusted_object: $trusted, object: $object}' "$work/inputs" >"$work/report"
save "$work/report"
text=$(probe_text "$work/tmp/shown")
echo "Observed $text"
finished=yes
