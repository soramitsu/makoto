#!/bin/sh
# Run the checks of `kamotsu learn` with finished programs, part by part.
#   commands-check.sh SEED BIN [PART ...]
#   commands-check.sh --list
# SEED is the compiler. BIN is the directory with kamotsu and makotoc, and
# ../libexec/makoto has the programs that they start. Without a PART all of
# them run, one after the other. --list prints their names. Parts share no
# files, so several machines can run them side by side.
#
# The output of every check goes through. The first check that fails ends its
# part and is named. The other parts still run, and the runner then ends with
# the status of the first failure. A part also says how much processor time
# each step took. A part that lacks a program of the host names it and fails
# with status 2.
#
# The checks that ask Lean need the pinned 4.30.0 where elan puts it, below
# ELAN_HOME or ~/.elan. Without it they are SKIPPED and counted, and the runner
# ends with status 3 when all others passed.
#
# A part first builds the test programs that several of its checks use. Set
# KEEP to a directory to keep them for another run of the same sources.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd "$here/../.." && pwd -P)
parts="models exact numeric structured graphs lookup compare lean proofs schedules search minimize warm wide
    training sequences"
usage() { echo "usage: commands-check.sh SEED BIN [PART ...] | commands-check.sh --list" >&2; exit 2; }
# The names have no spaces.
# shellcheck disable=SC2086
if [ "$#" = 1 ] && [ "$1" = --list ]; then printf '%s\n' $parts; exit; fi
[ "$#" -ge 2 ] || usage
refuse() { echo "commands-check.sh: $*" >&2; exit 2; }
absolute() { (CDPATH='' cd "$(dirname "$1")" && echo "$(pwd -P)/$(basename "$1")"); }
seed=$(absolute "$1") || refuse "no compiler at $1"
bin=$(CDPATH='' cd "$2" && pwd -P) || refuse "no directory $2"
shift 2
[ -f "$seed" ] && [ -x "$seed" ] || refuse "no compiler at $seed"
for file in "$bin/kamotsu" "$bin/makotoc" "$bin/../libexec/makoto/core-run"; do
    [ -x "$file" ] || refuse "no program $file"
done
stages=$(CDPATH='' cd "$bin/../libexec/makoto" && pwd -P)
# shellcheck disable=SC2086
[ "$#" -gt 0 ] || set -- $parts
for name do
    case " $(echo $parts) " in *" $name "*) ;; *) refuse "unknown part $name" ;; esac
done
# package/check.sh would leave out the directories that nobody may write.
[ "$(id -u)" != 0 ] || refuse "the checks need a user who is not root"
command -v "${CC:-cc}" > /dev/null || refuse "the checks need ${CC:-cc}"

tmp=$(mktemp -d "${TMPDIR:-/tmp}/learn-commands.XXXXXXXX")
trap 'chmod -R u+rwx "$tmp"; rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
tmp=$(CDPATH='' cd "$tmp" && pwd -P)
keep=${KEEP:-$tmp/keep}
mkdir -p "$keep" "$tmp/tmp"
keep=$(CDPATH='' cd "$keep" && pwd -P)
lean=${ELAN_HOME:-$HOME/.elan}/toolchains/leanprover--lean4---v4.30.0
# The scripts below read these. Some would then do less. No program may reach
# the witness store of the user.
unset KEEP CASES MAKOTOC MAKOTO_TOOL_SOURCES PROGRAM PROGRAMS RECORD TESTS LOOKUP_VERIFY NUMERIC_VERIFY TRAINING_VERIFY
unset KAMOTSU_EVIDENCE_CACHE
export LC_ALL=C TMPDIR="$tmp/tmp" XDG_CACHE_HOME="$tmp/cache"
: > "$tmp/skipped"

# One command of a part, and the processor time of its processes.
step() { # NAME COMMAND [ARGUMENT ...]
    step=$1
    shift
    echo "== $part: $step"
    times > "$tmp/before"
    ended=0
    "$@" < /dev/null || ended=$?
    times > "$tmp/after"
    if [ "$ended" != 0 ]; then
        echo "commands-check.sh: $part: $step FAILED with status $ended" >&2
        exit "$ended"
    fi
    awk -v name="$part: $step" '
        function seconds(t) { split(t, p, /[ms]/); return 60*p[1]+p[2] }
        FNR == 2 { sum = seconds($1)+seconds($2); if (NR == 2) first = sum }
        END { printf "== %s passed, %d s of processor time\n", name, sum-first+0.5 }' "$tmp/before" "$tmp/after"
}
run() { # SCRIPT [ARGUMENT ...], a check of this directory
    check=$1
    shift
    step "$check" sh "$here/$check" "$@"
    checks=$((checks+1))
}
ask() { # the same for a check that asks Lean
    if [ -x "$lean/bin/lean" ]; then run "$@"; return; fi
    echo "== $part: $1 SKIPPED, no Lean at $lean"
    echo "$part: $1" >> "$tmp/skipped"
}

# Programs that several checks use. They are complete once they have their name.
need() { # NAME
    [ ! -d "$keep/$1" ] || return 0
    new=$keep/$1.new
    sources=$here/$1_command
    rm -rf "$new"
    mkdir "$new"
    case $1 in
        # This front end checks no proofs. makotoc does.
        front) step "programs of front" env KEEP="$new" sh "$root/toolchain/front/check.sh" "$seed" makotoc ;;
        benchmark | compare | refine) step "programs of $1" sh "$sources/build.sh" "$seed" "$new/tools" ;;
        numeric | warm) step "programs of $1" sh "$sources/build.sh" "$seed" "$new/program" "$new/tests" ;;
        structured)
            step "programs of $1" sh "$sources/build.sh" "$seed" "$new/train" "$new/train_tests"
            step "program of $1 shapes" sh "$sources/shape_build.sh" "$seed" "$new/shapes" ;;
    esac
    mv "$new" "$keep/$1"
}
uses() { # PROGRAM ..., what a part needs besides the C compiler
    for tool do
        command -v "$tool" > /dev/null || { echo "commands-check.sh: $part needs $tool" >&2; exit 2; }
    done
}
front=$keep/front/makotoc
engine=$keep/compare/tools/engine
kamotsu=$bin/kamotsu
makotoc=$bin/makotoc

part_models() {
    run poisson/check.sh "$seed"
    run wide/check.sh "$seed"
    run training/route-check.sh "$seed"
    run training/selection-check.sh "$seed"
    run evaluate_command/table_check.sh "$seed"
    run evaluate_command/linked-check.sh "$kamotsu"
    run evaluate_command/command_check.sh "$kamotsu"
    run package/check.sh "$seed"
    run command-check.sh "$seed"
    run command-check.sh "$seed" "$kamotsu"
}
part_exact() {
    uses perl /usr/bin/time ps
    run exact/check.sh "$seed"
    run exact/command-check.sh "$seed" "$kamotsu"
    run exact/examples-check.sh "$seed" "$kamotsu"
    run exact/publish-check.sh "$seed" "$kamotsu"
    run exact/report-check.sh "$seed"
    run exact/standalone-check.sh "$seed" "$kamotsu"
    run exact/teacher-check.sh "$seed"
    run exact_command/answers_check.sh "$seed" "$kamotsu"
    run exact_command/command_check.sh "$kamotsu"
    run exact_command/walkthrough_check.sh "$seed" "$kamotsu"
}
part_numeric() {
    uses clang tar gzip
    need numeric
    export PROGRAM="$keep/numeric/program" TESTS="$keep/numeric/tests"
    run numeric_command/check.sh "$seed"
    unset PROGRAM TESTS
    run numeric_command/command-check.sh "$kamotsu" "$makotoc" "$keep/numeric/program"
    run training/generate-check.sh "$seed" "$makotoc" "$kamotsu"
    run training/cases-check.sh "$seed" "$kamotsu"
    export NUMERIC_TESTS=all
    run training/numeric-check.sh "$seed" "$kamotsu"
}
part_structured() {
    uses clang
    need front
    need structured
    run structured_command/cases_check.sh "$seed" "$front" "$keep/structured/train"
    run structured_command/shape_check.sh "$seed" "$makotoc" "$keep/structured/shapes"
    run training/fold-check.sh "$seed" "$kamotsu" "$keep/structured/train"
    export PROGRAMS="$keep/structured"
    run structured_command/check.sh "$seed" "$makotoc"
}
part_graphs() {
    uses jq
    need front
    # These two checks were written for the program of package_build.sh, which
    # takes the options without the word learn. The finished one can do all
    # that it can.
    printf '#!/bin/sh\nexec "%s" learn "$@"\n' "$kamotsu" > "$tmp/learn"
    chmod +x "$tmp/learn"
    run graph_command/text_check.sh "$seed"
    run graph_command/records_check.sh "$seed" "$front"
    run graph_command/network_check.sh "$seed" "$front" "$stages/core-run"
    run graph_command/ordered_check.sh "$tmp/learn" "$front" "$stages/core-run"
    run graph_command/package_check.sh "$tmp/learn"
}
part_lookup() {
    uses clang jq
    run lookup_command/check.sh "$seed" "$bin"
    run training/stage-check.sh "$kamotsu"
    export LOOKUP_TESTS=all
    run training/lookup-check.sh "$seed" "$kamotsu"
}
part_compare() {
    need front
    need compare
    run compare_command/check.sh "$keep/compare/tools" "$front" cases refinements tampered
    # Its unit tests and pairs are those of compare_command/check.sh.
    run equivalence/pair_checks/check.sh "$seed" "$keep/compare/tools"
    run equivalence/lean_recordings/check.sh "$seed" "$engine"
    run equivalence/modes-check.sh "$kamotsu"
    run compare_command/command_check.sh "$kamotsu" state refine contracts examples finite options trained
    run training/refinement_checks/check.sh "$seed" "$kamotsu"
}
part_lean() {
    if [ -x "$lean/bin/lean" ]; then
        need front
        need compare
    fi
    ask compare_command/check.sh "$keep/compare/tools" "$front" kernel
    ask equivalence/check.sh "$seed" "$front" "$engine"
    ask equivalence/lean-values-check.sh "$seed" "$front"
    ask equivalence/lean_recordings/kernel.sh "$seed" "$engine" "$lean"
}
part_proofs() {
    uses tar gzip
    need front
    run equivalence/diagram-check.sh "$seed"
    run equivalence/contract-check.sh "$seed" "$front"
    run equivalence/model_recordings/check.sh "$seed"
    run equivalence/recordings/check.sh "$seed"
    run proof_command/claims-check.sh "$seed" "$front"
    run proof_command/loops-check.sh "$seed" "$front"
    run proof_command/schedules-check.sh "$seed" "$front"
}
part_schedules() {
    need front
    need refine
    export MAKOTOC="$front"
    run refine_command/check.sh "$keep/refine/tools"
}
part_search() {
    uses clang tar gzip
    need front
    need benchmark
    mkdir "$tmp/std"
    cp "$root/std/intrinsics.spec.mkt" "$tmp/std/"
    run benchmark_command/check.sh "$keep/benchmark/tools" "$front" "$tmp/std"
    run refine_command/command_check.sh "$kamotsu"
    run training/state_checks/transitions-check.sh "$seed" "$front"
    run training/state_checks/assumption-check.sh "$kamotsu"
    run training/state_checks/check.sh "$seed" "$kamotsu"
    run training/state_checks/refine-check.sh "$seed" "$kamotsu"
}
part_minimize() {
    uses perl /usr/bin/time ps
    run big/prefix-check.sh "$seed" "$kamotsu"
    run minimize_command/check.sh "$kamotsu"
}
part_warm() {
    uses clang bc tar gzip
    need warm
    export PROGRAM="$keep/warm/program" TESTS="$keep/warm/tests" MAKOTO_SEED="$seed"
    run warm_command/check.sh "$seed"
    run warm_command/command-check.sh "$kamotsu" "$keep/warm/program"
}
part_wide() {
    uses clang tar gzip
    run wide_command/check.sh "$seed" "$bin"
    run training/induction-check.sh "$seed" "$kamotsu"
    run training/families-check.sh "$seed" "$kamotsu"
}
part_training() {
    uses clang
    run training/shapes-check.sh "$seed" "$kamotsu"
    run training/feature_checks/check.sh "$seed" "$kamotsu"
    run training/output_checks/check.sh "$seed" "$kamotsu"
    run training/composition/check.sh "$seed" "$kamotsu"
}
part_sequences() {
    uses clang
    run training/finite_checks/check.sh "$seed" "$kamotsu"
    run training/sequence_checks/guards-check.sh "$seed" "$kamotsu"
    run training/sequence_checks/counts-check.sh "$seed" "$kamotsu"
    run training/sequence_checks/claims-check.sh "$seed" "$kamotsu"
    run training/sequence_checks/check.sh "$seed" "$kamotsu"
}

status=0
failed=
for part do
    checks=0
    # A condition would turn off -e in the whole part.
    set +e
    (
        set -e
        "part_$part"
        echo "$part: $checks checks passed"
    )
    ended=$?
    set -e
    [ "$ended" = 0 ] || { failed="$failed $part"; [ "$status" != 0 ] || status=$ended; }
    rm -rf "$tmp/cache"
done
skipped=$(wc -l < "$tmp/skipped" | tr -d ' ')
if [ "$skipped" != 0 ]; then
    echo "$skipped checks were SKIPPED:"
    cat "$tmp/skipped"
    [ "$status" != 0 ] || status=3
fi
[ -z "$failed" ] || echo "commands-check.sh: FAILED:$failed" >&2
exit "$status"
