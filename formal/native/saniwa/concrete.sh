#!/usr/bin/env bash
# Process adapter for the private concrete verifier. All paths except the
# input object belong to the verifier. Never source a tool or plan file.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
root=$(cd "$here/../../.." && pwd -P)
usage() {
    cat >&2 <<'HELP'
usage: bash concrete.sh tools
       bash concrete.sh compile TOOLS ROOT MODULE SOURCE [SEARCH_DIR ...]
       bash concrete.sh worker TOOLS DIRECTORY
       bash concrete.sh export TOOLS BASE_DIR WRAPPER OUTPUT PLAN ORDINAL LABEL
       bash concrete.sh decode TOOLS PLAN ORDINAL LABEL OBJECT
       bash concrete.sh admit TOOLS WORKER BASE_DIR PLAN ORDINAL LABEL OBJECT [COUNTS]
HELP
    exit 2
}
case ${1:-} in
    tools) (( $# == 1 )) || usage ;;
    compile) (( $# >= 5 )) || usage ;;
    worker) (( $# == 3 )) || usage ;;
    export) (( $# == 8 )) || usage ;;
    decode) (( $# == 6 )) || usage ;;
    admit) (( $# == 8 || $# == 9 )) || usage ;;
    *) usage ;;
esac
umask 077
stage=$(mktemp -d)
trap 'rm -rf "$stage"' EXIT
trap 'exit 1' HUP INT TERM
stage=$(cd "$stage" && pwd -P)
checker=$(sh "$here/concrete_checks/build.sh" "$stage")
if [[ $1 == tools ]]; then
    (
        cd "$root"
        cargo run --locked --release -q -p saniwa --example norito_span_evidence -- tools >"$stage/tools"
        cargo metadata --no-deps --format-version 1 >"$stage/metadata"
    )
    "$checker" tools "$stage/tools" "$stage/metadata"
    exit
fi
"$checker" paths "$2" >"$stage/paths"
lean='' kernel='' decoder='' exporter=''
while IFS= read -r -d '' key && IFS= read -r -d '' value; do
    case $key in
        lean) lean=$value ;;
        kernel) kernel=$value ;;
        decoder) decoder=$value ;;
        exporter) exporter=$value ;;
    esac
done <"$stage/paths"
[[ $lean == /* && $kernel == /* && $decoder == /* && $exporter == /* ]] || usage

compile_module() {
    local dir=$1 name=$2 src=$3 search=$4 file
    file=$("$checker" module "$name")
    mkdir -p "$dir/$(dirname "$file")"
    cp "$src" "$dir/$file"
    if ! (cd "$dir" && LEAN_PATH="$search" "$lean" -j1 -R "$dir" -o "$dir/${file%.lean}.olean" "$dir/$file") \
        >"$stage/stdout" 2>"$stage/stderr"; then
        printf 'Lean refused %s: ' "$name" >&2
        "$checker" diagnostic "$stage/stdout" "$stage/stderr"
        exit 1
    fi
}

# Makoto checks the complete goal inventory and selects one ordered row.
# It writes the exact import/exclusion plan for the Lean worker.
select_goal() {
    "$checker" plan "$1" "$2" "$3" "$stage/plan.json" >"$stage/selected"
    {
        IFS= read -r -d '' base
        IFS= read -r -d '' id
        IFS= read -r -d '' digest
    } <"$stage/selected"
}
case $1 in
    compile)
        dir=$(cd "$3" && pwd -P)
        name=$4 src=$5
        shift 5
        search=
        for item in "$@"; do
            item=$(cd "$item" && pwd -P)
            [[ $item != *:* ]] || usage
            search=$search${search:+:}$item
        done
        compile_module "$dir" "$name" "$src" "$search" ;;
    worker)
        mkdir -p "$3"
        dir=$(cd "$3" && pwd -P)
        [[ $dir != *:* ]] || usage
        for name in Screen Wire Admission; do
            compile_module "$dir" "Saniwa.$name" "$root/formal/saniwa/Saniwa/$name.lean" "$dir"
        done
        cp "$here/ConcreteAdmission.lean" "$dir/"
        printf '%s\n' "$dir/ConcreteAdmission.lean" ;;
    export)
        select_goal "$6" "$7" "$8"
        mkdir "$stage/empty"
        "$exporter" "$kernel" "$stage/empty" "$3" "$4" "$5" "$base" "$id" "$digest" "$7" ;;
    decode)
        select_goal "$3" "$4" "$5"
        "$decoder" decode "$base" "$id" "$digest" "$6" ;;
    admit)
        dir=$(cd "$(dirname "$3")" && pwd -P)
        worker=$dir/$(basename "$3")
        [[ $dir != *:* ]] || usage
        imports=$(cd "$4" && pwd -P)
        select_goal "$5" "$6" "$7"
        private=$stage/evidence.a2.json
        "$checker" snapshot "$8" "$private"
        "$decoder" decode "$base" "$id" "$digest" "$private" >"$stage/counts"
        rc=0
        (cd "$dir" && LEAN_PATH="$dir" "$lean" --run "$worker" "$kernel" "$imports" \
            "$stage/plan.json" "$7" "$6" "$private") >"$stage/stdout" 2>"$stage/stderr" || rc=$?
        "$checker" verdict "$rc" "$stage/stdout" "$stage/stderr"
        if (( $# == 9 )); then "$checker" snapshot "$stage/counts" "$9"; fi ;;
esac
