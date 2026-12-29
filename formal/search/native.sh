#!/usr/bin/env bash
# The Makoto checker assembles the corpus, plans controls, joins observations
# and formats the verdict. The two Rust observers build independently.
set -eo pipefail
export LC_ALL=C
here=$(cd "$(dirname "$0")" && pwd -P)
root=$(cd "$here/../.." && pwd -P)
usage() {
    cat <<'HELP'
Usage: bash native.sh --work DIR [--libraries DIR] [--jobs N] [--report FILE]
       [--generated N] [--core FILE ...] [--controls [NAME ...]]
       [--base OTHER_TREE | --built --cases N --mutations N --seed N --only NAME ...]
Compare native calls with the interpreter, or compare two compilers with --base.
Use a dedicated work directory. Its programs and emitted C are replaced on each run.
HELP
}
bad() { usage >&2; exit 2; }
work='' libs=$root/libraries base='' report='' cases=60 mutations=0 seed=1 jobs=4 generated=''
built=0 filtered=0 checks=0
core=() only=() selected=()
while (($#)); do
    flag=$1
    shift
    case $flag in
        --work|--libraries|--base|--report|--cases|--mutations|--seed|--jobs|--generated)
            (($#)) && [[ -n $1 && $1 != --* ]] || bad
            case $flag in
                --work) work=$1 ;; --libraries) libs=$1 ;; --base) base=$1 ;;
                --report) report=$1 ;; --cases) cases=$1 ;; --mutations) mutations=$1 ;;
                --seed) seed=$1 ;; --jobs) jobs=$1 ;; --generated) generated=$1 ;;
            esac
            shift ;;
        --core|--only|--controls)
            case $flag in
                --core) core=() ;; --only) filtered=1; only=() ;; --controls) checks=1; selected=() ;;
            esac
            while (($#)) && [[ $1 != --* ]]; do
                case $flag in
                    --core)
                        [[ -f $1 && $1 != *$'\n'* && $1 != *$'\r'* ]] || bad
                        core+=("$(cd "$(dirname "$1")" && pwd -P)/$(basename "$1")") ;;
                    --only) only+=("$1") ;;
                    --controls) selected+=("$1") ;;
                esac
                shift
            done ;;
        --built) built=1 ;;
        --help|-h) usage; exit 0 ;;
        *) bad ;;
    esac
done
[[ -n $work && $jobs =~ ^[1-9][0-9]*$ ]] || bad
if [[ -n $base ]]; then
    (( !built && !filtered && ${#selected[@]} == 0 )) || bad
    [[ $cases == 60 && $mutations == 0 && $seed == 1 ]] || bad
    base=$(cd "$base" && pwd -P)
    generated=${generated:-100}
else
    generated=${generated:-4}
fi
for value in "$generated" "$cases" "$mutations" "$seed"; do
    [[ $value =~ ^(0|[1-9][0-9]*)$ ]] || bad
done
libs=$(cd "$libs" && pwd -P)
mkdir -p -- "$work"
work=$(cd "$work" && pwd -P)
stage=$(mktemp -d "$work/.compiler-checks.XXXXXXXX")
trap 'rm -rf "$stage"' EXIT
trap 'exit 1' HUP INT TERM
checker=$(sh "$here/compiler_checks/build.sh" "$stage")
checker=$(realpath "$checker")
generator=$(sh "$here/programs/build.sh" "$stage")
generator=$(realpath "$generator")
contains() {
    local needle=$1 x
    shift
    for x in "$@"; do
        if [[ $x == "$needle" ]]; then return 0; fi
    done
    return 1
}
"$checker" controls list >"$stage/names"
for name in "${selected[@]}"; do grep -Fxq -- "$name" "$stage/names" || bad; done

# Preserve the relative names used to select and deduplicate source samples.
mkdir "$stage/programs"
(
    cd "$root"
    {
        find crates/makoto-cgen/src crates/makoto-cgen/tests -type f -name '*.rs'
        printf '%s\n' crates/kamotsu/tests/*.rs
    } >"$stage/rust"
    printf '%s\n' examples/norito/benchmark/*.mkt formal/search/targets/*.mkt examples/*/src/main.mkt >"$stage/examples"
    count=$generated
    if [[ $count == 0 ]]; then count=1; fi
    "$generator" data-range 0 "$count" "$here/programs/templates/data.mkt.in" >"$stage/data"
    "$generator" collections-range 0 "$count" 6 - >"$stage/collections"
    "$checker" corpus "$libs" "$stage/rust" "$stage/examples" "$stage/data" "$stage/collections" "$count" "$stage/programs"
)
replace_dir() {
    local name=$1
    if [[ -e $work/$name || -L $work/$name ]]; then mv "$work/$name" "$stage/prior-$name"; fi
    mv "$stage/$name" "$work/$name"
}
replace_dir programs
files=()
(
    cd "$work/programs"
    for p in *.mkt; do printf '%s\n' "${p%.mkt}"; done | sort
) >"$stage/stems"
while IFS= read -r stem; do
    if (( !filtered )) || contains "$stem" "${only[@]}"; then files+=("$work/programs/$stem.mkt"); fi
done <"$stage/stems"
files+=("${core[@]}")
: >"$stage/core"
for p in "${core[@]}"; do printf '%s\n' "$p" >>"$stage/core"; done

build() {
    local side=$1 tree=$2 package=$stage/$1
    local target=$work/target src=native_claims.rs
    if [[ $side != driver ]]; then target=$work/target-$side; src=emitted.rs; fi
    mkdir -p "$package/src"
    cp "$here/$src" "$package/src/main.rs"
    cp "$tree/Cargo.lock" "$package/"
    "$checker" manifest "$tree" "$side" >"$package/Cargo.toml"
    (
        cd "$package"
        CARGO_TARGET_DIR=$target cargo build --release --offline --quiet -j "${CARGO_BUILD_JOBS:-4}"
    )
}

if [[ -n $base ]]; then
    observer=emitted.rs
    mode=emissions
    extra=()
    for side in before after; do
        tree=$root
        if [[ $side == before ]]; then tree=$base; fi
        build "$side" "$tree"
        mkdir "$stage/c-$side"
        replace_dir "c-$side"
        driver=$work/target-$side/release/emitted_$side
        # Use the same strided batches on both sides.
        batch=0
        pids=()
        for ((i=0; i<jobs && i<${#files[@]}; ++i)); do
            args=()
            for ((j=i; j<${#files[@]}; j+=jobs)); do args+=("${files[j]}"); done
            "$driver" "$work/c-$side" "${args[@]}" >"$stage/batch-$i" 2>"$stage/error-$i" &
            pids+=("$!")
        done
        failed=0
        for pid in "${pids[@]}"; do
            if ! wait "$pid"; then
                "$checker" failed "$side" "$stage/error-$batch" || failed=1
            fi
            batch=$((batch + 1))
        done
        if ((failed)); then exit 1; fi
        for ((i=0; i<batch; ++i)); do cat "$stage/batch-$i"; done >"$stage/$side.lines"
    done
    "$checker" emissions "$stage/before.lines" "$stage/after.lines" "${#files[@]}" "$checks" >"$stage/input"
else
    observer=native_claims.rs
    mode=calls
    extra=("$cases" "$mutations" "$seed")
    driver=$work/native_claims
    if (( !built )); then
        build driver "$root"
        cp "$work/target/release/native_claims" "$stage/native_claims"
        mv -f "$stage/native_claims" "$driver"
    fi
    [[ -f $driver && -x $driver && ! -L $work/runs ]] || bad
    mkdir -p "$stage/results" "$work/runs"
    id=0
    queue() {
        printf '%09d\0%s\0%s\0' "$id" "$1" "$2"
        id=$((id + 1))
    }
    {
        for p in "${files[@]}"; do queue normal "$p"; done
        if ((checks)); then
            while IFS= read -r name; do
                if (( ${#selected[@]} == 0 )) || contains "$name" "${selected[@]}"; then queue plant "$name"; fi
            done <"$stage/names"
        fi
    } >"$stage/jobs"
    if [[ -s $stage/jobs ]]; then
        xargs -0 -P "$jobs" -n 3 bash "$here/compiler_checks/worker.sh" \
            "$checker" "$driver" "$work" "$stage" "$cases" "$mutations" "$seed" <"$stage/jobs" || exit 1
    fi
    # Merge in request order, regardless of process completion order.
    shopt -s nullglob
    for kind in normal planted; do
        for row in "$stage/results/"*."$kind"; do cat "$row"; done >"$stage/$kind"
    done
    "$checker" calls "$stage/normal" "$stage/planted" "$checks" >"$stage/input"
fi
"$checker" "$stage/input" >"$stage/checked"
code=0
(
    cd "$here"
    printf '%s\n' native.sh "$observer" programs/{build.sh,Kamotsu.toml,templates/data.mkt.in,src/*.mkt} \
        compiler_checks/{build.sh,worker.sh,Kamotsu.toml,src/*.mkt} >"$stage/sources"
    "$checker" report "$mode" "$stage/checked" "$stage/sources" "$stage/core" "$generated" "$stage/report" "${extra[@]}"
) || code=$?
if ((code > 1)) || [[ ! -s $stage/report ]]; then exit 2; fi
if [[ -n $report ]]; then cp "$stage/report" "$report"; fi
exit "$code"
