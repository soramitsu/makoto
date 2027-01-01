# Run the pinned Lean tools on local sources in a private directory. Only
# complete transcripts reach the Makoto checkers. Nothing here loads code
# or object files from an archive.
# Loaded after common.sh.
# shellcheck shell=sh disable=SC2016,SC2034,SC2154

module_path() {
    if [ "$1" = CoreJson ]; then
        printf '%s/formal/lean/audit/NativeProof/CoreJson.lean\n' "$root"
    else
        printf '%s/%s.lean\n' "$win" "$1"
    fi
}
stage_module() { cp "$(module_path "$2")" "$1/$2.lean"; }

# prepare_toolchain DIRECTORY selects the pinned toolchain and requires the
# compiler on the path to report exactly that version.
prepare_toolchain() {
    cp "$root/formal/lean/lean-toolchain" "$1/lean-toolchain"
    expected=$(tr -d '\r\n' <"$1/lean-toolchain")
    expected=${expected#leanprover/lean4:v}
    actual=$(cd "$1" && lean --version) || die 'lean --version failed'
    case $actual in "Lean (version $expected,"*) ;; *) die "expected Lean $expected, found $actual" ;; esac
    # Logs stay outside the directory that becomes an archive.
    logs=$1.logs
    mkdir "$logs"
}

# Run one tool inside the directory $proof, with standard input passed on.
# The background process is the tool itself, so that a signal can stop it.
# A nonempty `limit` stops the tool after that many seconds.
limit=''
in_proof() {
    tool_status=0
    {
        (
            cd "$proof" || exit 1
            LEAN_PATH=$(host_path "$proof")
            export LEAN_PATH
            exec "$@"
        ) <&3 3<&- &
    } 3<&0
    child=$!
    if [ -n "$limit" ]; then
        elapsed=0
        while kill -0 "$child" 2>/dev/null; do
            if [ "$elapsed" -ge "$limit" ]; then
                kill "$child" 2>/dev/null || :
                wait "$child" 2>/dev/null || :
                child=''
                die "timeout after $limit seconds"
            fi
            elapsed=$((elapsed+1))
            sleep 1
        done
    fi
    wait "$child" || tool_status=$?
    child=''
    return "$tool_status"
}

# compile_module DIRECTORY MODULE checks DIRECTORY/MODULE.lean twice and
# leaves its transcript in DIRECTORY.logs/MODULE.
compile_module() {
    proof=$1 module=$2
    transcript=$1.logs/$2 lean_status=0 warned=0
    in_proof lean -s 131072 -j 2 -o "$module.olean" "$module.lean" >"$transcript" 2>&1 || lean_status=$?
    # Status 1 of grep is the only proof that there is no warning.
    grep -Fq 'warning:' "$transcript" || warned=$?
    if [ "$lean_status" != 0 ] || [ "$warned" != 1 ]; then
        echo "$module failed Lean checking" >&2
        cat "$transcript" >&2
        exit 1
    fi
    in_proof leanchecker "$module" || die "leanchecker refused $module"
}
# Compile a module that must not print anything.
compile_silent() {
    compile_module "$1" "$2"
    if [ -s "$1.logs/$2" ]; then die "unexpected $3 from $2"; fi
}

# compile_c_tool DIRECTORY NAME SOURCE... sets tool to the new executable.
compile_c_tool() {
    proof=$1 tool=$1/$2$exe
    shift 2
    if $windows; then
        # The bundled Windows Clang can fail to rename its temporary objects
        # during a combined compile and link. Keep them in the private directory.
        in_proof leanc -O2 -c "$@" || die 'leanc did not compile the local model'
        for source do
            shift
            set -- "$@" "${source%.c}.o"
        done
    fi
    in_proof leanc -O2 "$@" -o "$tool" || die 'leanc did not link the local model'
}

# check_dependencies LABEL LOG THEOREM... compares every printed axiom list.
check_dependencies() (
    label=$1 log=$2
    shift 2
    scratch=$(mktemp -d "$work/names.XXXXXXXX")
    jq -cn '$ARGS.positional' --args -- "$@" >"$scratch/names"
    check_names "$label" "$log" "$scratch/names"
    rm -rf "$scratch"
)
# The same check with the expected theorems in a JSON file.
check_names() (
    scratch=$(mktemp -d "$work/names.XXXXXXXX")
    lines "$2" >"$scratch/log"
    encode -n --slurpfile names "$3" --slurpfile log "$scratch/log" '{names:$names[0],log:$log[0]}' >"$scratch/request"
    check_as "unexpected proof dependencies for $1" "$scratch/result" refinement transcript "$scratch/request"
    rm -rf "$scratch"
)
# one_theorem LOG NAME requires the transcript of exactly one theorem.
one_theorem() {
    printf "'%s' depends on axioms: [propext, Classical.choice, Quot.sound]\n" "$2" >"$1.theorem" &&
        lines "$1.theorem" >"$1.expected" && lines "$1" >"$1.actual" && cmp -s "$1.expected" "$1.actual"
}

# compile_job JOBS DIRECTORY INDEX compiles one [module, source, expected]
# row. A null source selects the module of that name in this checkout.
compile_job() {
    job=$(mktemp -d "$work/job.XXXXXXXX")
    sed -n "$(($3+1))p" "$1" >"$job/row"
    job_module=$(jq -r '.[0]' "$job/row")
    case $job_module in ''|*[!A-Za-z0-9_]*) die "invalid proof module $job_module" ;; esac
    if own_source "$job/row"; then
        jq -j '.[1]' "$job/row" >"$2/$job_module.lean"
    else
        stage_module "$2" "$job_module"
    fi
    compile_module "$2" "$job_module"
    if holds "$job/row" '.[2]|type=="object"'; then
        check_proof_log "$(jq -r '.[2].stage' "$job/row")" "$(jq -r '.[2].name' "$job/row")" "$2.logs/$job_module"
    elif [ -s "$2.logs/$job_module" ] || holds "$job/row" '.[2]!=[]'; then
        jq -c '.[2]' "$job/row" >"$job/names"
        check_names "$job_module" "$2.logs/$job_module" "$job/names"
    fi
    rm -rf "$job"
}
# compile_all JOBS DIRECTORY compiles the rows in order.
compile_all() {
    row=0
    rows=$(($(wc -l <"$1")))
    while [ "$row" -lt "$rows" ]; do
        compile_job "$1" "$2" "$row"
        row=$((row+1))
    done
}
# compile_waves WAVES DIRECTORY compiles independent rows at the same time
# and finishes each wave before starting the next.
compile_waves() {
    wave=0
    waves=$(jq length "$1")
    while [ "$wave" -lt "$waves" ]; do
        jq -c --argjson wave "$wave" '.[$wave][]' "$1" >"$1.jobs"
        pool "$(($(wc -l <"$1.jobs")))" compile_job "$1.jobs" "$2"
        wave=$((wave+1))
    done
}
