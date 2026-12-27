# shellcheck shell=sh disable=SC2034,SC2154
# Callers supply root and consume the option variables and artifact paths.
# POSIX host operations shared by the Makoto benchmark entry points.
# Callers set root to the absolute checkout root and declare any optional
# switches in bench_flags before calling bench_init DEFAULT_TRIALS "$@".

bench_usage() {
    printf 'usage: %s [--kamotsu PATH] [--makotoc PATH] [--report FILE]' "$0"
    if [ "$bench_default" != 0 ]; then printf ' [--trials EVEN]'; fi
    for bench_flag in ${bench_flags:-}; do
        if [ "$bench_flag" = --probes ]; then printf " [--probes N]"; else printf " [%s]" "$bench_flag"; fi
    done
    printf '\n'
}

bench_bad_option() {
    bench_usage >&2
    exit 2
}

bench_init() {
    bench_default=$1
    shift
    kamotsu=kamotsu
    makotoc=makotoc
    report=
    trials=$bench_default
    all_inputs=0 failures=0 all_success=0 stop_predicate=0 isolate_fold=0
    perfect=0 reserve_only=0 flat=0 finite=0
    while [ "$#" -gt 0 ]; do
        case $1 in
            -h|--help) bench_usage; exit 0 ;;
            --kamotsu|--makotoc|--report|--trials)
                [ -n "${2:-}" ] || bench_bad_option
                case $1 in
                    --kamotsu) kamotsu=$2 ;;
                    --makotoc) makotoc=$2 ;;
                    --report) report=$2 ;;
                    --trials) [ "$bench_default" != 0 ] || bench_bad_option; trials=$2 ;;
                esac
                shift ;;
            *)
                case " ${bench_flags:-} " in *" $1 "*) ;; *) bench_bad_option ;; esac
                case $1 in
                    --all-inputs) all_inputs=1 ;;
                    --all-success) all_success=1 ;;
                    --failures) failures=1 ;;
                    --stop-predicate) stop_predicate=1 ;;
                    --isolate-fold) isolate_fold=1 ;;
                    --perfect) perfect=1 ;;
                    --reserve-only) reserve_only=1 ;;
                    --flat) flat=1 ;;
                    --finite) finite=1 ;;
                    --probes)
                        case ${2:-} in ''|*[!0-9]*|??????*) bench_bad_option ;; esac
                        probes=$2
                        shift ;;
                    *) bench_bad_option ;;
                esac ;;
        esac
        shift
    done
    if [ "$bench_default" != 0 ]; then
        case $trials in *[!0-9]*|??????*|*[13579]) bench_bad_option ;; esac
        [ "$trials" -ge 2 ] && [ "$trials" -le 65536 ] || bench_bad_option
    fi
    command -v jq >/dev/null || { echo "benchmark.sh requires jq" >&2; exit 1; }
    tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-bench.XXXXXXXX")
    trap 'rm -rf "$tmp"' EXIT
    trap 'exit 1' HUP INT TERM
    mkdir -p "$tmp/helper/src" "$tmp/helper/ranking"
    cp "$root/tools/bench/Kamotsu.toml" "$tmp/helper/"
    cp "$root/tools/bench/src/main.mkt" "$tmp/helper/src/"
    cp -R "$root/tools/bench/ranking/src" "$root/tools/bench/ranking/Kamotsu.toml" "$tmp/helper/ranking/"
    if ! "$kamotsu" --package "$tmp/helper" build >"$tmp/helper.log" 2>&1; then
        cat "$tmp/helper.log" >&2
        exit 1
    fi
    clock=$tmp/helper/target/debug/bench_tools
}

bench_learn() {
    bench_source=$1 bench_output=$2 bench_item=$3 bench_as=$4
    shift 4
    bench_start=$("$clock")
    "$kamotsu" --package "$bench_source" learn --item "$bench_item" --as "$bench_as" \
        --optimize latency --out "$bench_output" "$@"
    bench_end=$("$clock")
    learned=$((bench_end - bench_start))
    [ "$learned" -gt 0 ] || exit 1
    cmp "$bench_source/Kamotsu.toml" "$bench_output/Kamotsu.toml"
    for bench_path in "$bench_source/src/"*.mkt; do
        bench_file=${bench_path##*/}
        bench_dest=$bench_output/src/$bench_file
        if [ "$bench_file" = "${bench_as%%::*}.mkt" ]; then
            if [ ! -f "$bench_dest" ] || cmp -s "$bench_path" "$bench_dest"; then
                echo "expected a new body for $bench_as" >&2
                exit 1
            fi
        else
            cmp "$bench_path" "$bench_dest"
        fi
    done
}

bench_replay() {
    bench_start=$("$clock")
    "$kamotsu" --package "$1" learn --check-equivalence
    bench_end=$("$clock")
    replay=$((bench_end - bench_start))
    [ "$replay" -gt 0 ] || exit 1
}

# Recompute latency, paired speedup and first minimum in Makoto. Package
# the per-implementation comparison only for the fixtures that require it.
bench_selection() {
    jq -cS . "$1" > "$tmp/selection.json"
    "$clock" selection "$tmp/selection.json" || { echo "invalid native selection for $2" >&2; exit 1; }
    jq --arg item "$2" --arg arch "$3" --argjson limit "$4" -f "$root/tools/bench/selection.jq" "$1"
}

# Compile a private release against the fitted source. Early scalar examples
# use the pure 0.1 profile. Recheck the same sources in 0.2 for the time effect.
bench_build() {
    bench_dir=$(mktemp -d "$tmp/driver.XXXXXXXX")
    mkdir "$bench_dir/src"
    cp "$1/"*.mkt "$bench_dir/src/"
    sed '/^\[dependencies\]/,$d' "$root/tools/bench/Kamotsu.toml" > "$bench_dir/Kamotsu.toml"
    cp "$root/tools/bench/Kotowari.toml" "$bench_dir/"
    if [ "$#" -gt 1 ]; then
        mkdir "$bench_dir/library"
        cp -R "$2/src" "$bench_dir/library/"
        sed 's/^makoto = "0.1.0"/makoto = "0.2.0"/; s/^proof_profile = "makoto-linear\/3"/proof_profile = "makoto-linear\/4"/' \
            "$2/Kamotsu.toml" > "$bench_dir/library/Kamotsu.toml"
        bench_name=$(sed -n 's/^name = "\([a-zA-Z0-9_]*\)"$/\1/p' "$2/Kamotsu.toml")
        [ -n "$bench_name" ] || exit 1
        printf '\n[dependencies]\n%s = { path = "library" }\n' "$bench_name" >> "$bench_dir/Kamotsu.toml"
    fi
    if ! "$kamotsu" --package "$bench_dir" build --release --native-proofs --unreviewed > "$bench_dir/build.log" 2>&1; then
        tail -100 "$bench_dir/build.log" >&2
        exit 1
    fi
    driver=$bench_dir/target/release/bench_tools
    ofuda=$driver.ofuda
}
