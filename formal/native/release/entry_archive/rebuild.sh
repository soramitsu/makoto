# shellcheck shell=bash
# Recompile the verified text against just the selected import directory.
# For a reflected module Lean must regenerate the same SAT problem and
# replay the archived bytes. A separate RUP reader checks the result.
rebuild_module() (
    set -eu
    local name=$1 source_hash=$2 object_hash=$3 cnf=$4 lrat=$5
    local root=$6 rel scratch source object setup
    : "${work:?}" "${stage:?}" "${native:?}" "${formal:?}" "${suite:?}"
    [[ $name =~ ^[A-Za-z_][A-Za-z_0-9]*(\.[A-Za-z_][A-Za-z_0-9]*)*$ ]] || return 1
    rel=${name//.//}
    scratch=$work/rebuild/$name
    mkdir -p "$scratch"
    source=$root/$rel.lean
    object=$scratch/${rel##*/}.olean
    "$suite" check-hash "$source" "$source_hash" >/dev/null
    set --
    setup=$formal/.lake/build/ir/$rel.setup.json
    if [[ $name = MakotoPkg.Defs ]]; then
        set -- -DautoImplicit=false -Dlinter.unusedVariables=false -DmaxRecDepth=4096
    elif [[ $name = Makoto.* && -f $setup ]]; then
        set -- --setup "$setup"
    fi
    if [[ $cnf != - ]]; then
        export MAKOTO_CORE_REPLAY_DIR=$stage/assertions/$name MAKOTO_CORE_LRAT_DIR=$scratch
        set -- "$@" "-Dsat.solver=$native/core_lrat.sh"
    fi
    cd "$formal"
    LEAN_PATH=$root lean -j1 "$@" -DwarningAsError=true -R "$root" -o "$object" "$source" >"$scratch/compile.log" 2>&1 || {
        tail -c 3000 "$scratch/compile.log" >&2
        exit 1
    }
    "$suite" check-hash "$object" "$object_hash" >/dev/null
    if [[ $cnf != - ]]; then
        "$suite" check-hash "$scratch/problem.cnf" "$cnf" >/dev/null
        "$suite" check-hash "$scratch/refutation.lrat" "$lrat" >/dev/null
        # Keep fallback compiler outputs private to each concurrent job.
        work=$scratch literal_rup "$scratch"
    fi
    rm -rf "$scratch"
    printf 'Replayed %s\n' "$name"
)

rebuild_archive() {
    local root=$1 names=$2 checks=$3
    local name source_hash object_hash cnf lrat job failed=0
    local jobs=()
    jq -er --slurpfile sat "$checks" '
        to_entries|sort_by(.key)[]|.key as $name |
        [$name,.value.source_sha256,.value.object_sha256,
         ($sat[0][$name].cnf//"-"),($sat[0][$name].lrat//"-")]|@tsv' "$names" >"$work/rebuild-list"
    while IFS=$'\t' read -r name source_hash object_hash cnf lrat; do
        rebuild_module "$name" "$source_hash" "$object_hash" "$cnf" "$lrat" "$root" </dev/null &
        jobs+=("$!")
        if [[ ${#jobs[@]} = 2 ]]; then
            for job in "${jobs[@]}"; do wait "$job" || failed=1; done
            [[ $failed = 0 ]] || return 1
            jobs=()
        fi
    done <"$work/rebuild-list"
    if [[ ${#jobs[@]} = 1 ]]; then wait "${jobs[0]}"; fi
}
