# Shared by the measurement hosts and by the archived trajectory checks.
# The interpreter is only a library host for the pinned third-party bindings.
coco_binding() (
    set -eu
    python=$(command -v "${PYTHON:-python3}")
    case $python in /*) ;; *) python=$PWD/$python ;; esac
    "$python" -B -m sysconfig > "$2/coco.sysconfig"
    bindir=$(awk -F '"' '$1 ~ /^[[:space:]]*BINDIR = / {print $2}' "$2/coco.sysconfig")
    version=$(awk -F '"' '$1 ~ /^[[:space:]]*VERSION = / {print $2}' "$2/coco.sysconfig")
    config=$bindir/python$version-config
    [ -x "$config" ] || { echo "Missing CPython development tools at $config" >&2; exit 1; }
    # The -config utility returns argument lists for this interpreter.
    # shellcheck disable=SC2046
    "${CXX:-c++}" -std=c++17 -O2 -ffp-contract=off -Wall -Wextra \
        -DCOCO_PYTHON="\"$python\"" $("$config" --includes) \
        "$1/coco/$3.cc" $("$config" --embed --ldflags) -o "$2/coco-$3"
)

coco_compile() {
    coco_binding "$1" "$2" record
}

# Use the named plans for both the worker pool and its independent checks.
coco_plan() (
    set -eu
    here=$1
    if [ -d "$here/archives" ]; then here=$(CDPATH='' cd "$here/archives" && pwd -P); fi
    root=$(CDPATH='' cd "$here/../../.." && pwd -P)
    seed=${MAKOTO_SEED:-$root/target/toolchain/makoto-seed}
    tmp=$2
    plan=$3
    case $plan in
        coco) set -- bytes decimal fs ;;
        bench) set -- bytes decimal mt19937 ;;
        *) exit 2 ;;
    esac
    sh "$root/toolchain/maintainer/reference-input.sh" "$here/$plan/src/main.mkt" "$tmp/$plan-src" \
        "$@" -- > "$tmp/$plan.input"
    "$seed" < "$tmp/$plan.input" > "$tmp/$plan.c"
    "${CC:-cc}" -std=c11 -O2 -fwrapv -fno-strict-aliasing -Werror=return-type \
        "$tmp/$plan.c" -o "$tmp/${plan}_plan"
)

# The caller builds the checked packer once for planning, capture and CSVs.
coco_costs() (
    set -eu
    sh "$1/coco/solver.sh" "$3" "$2/previous.so" "$4"
    coco_compile "$1" "$2"
    cd "$2"
    ./pack 0 > plan
    ./coco-record record ./previous.so < plan > packets
    ./pack 1 < packets > costs.bin
)

# Build the named policy for an untimed replay.
coco_solver() (
    set -eu
    [ "$#" = 4 ] || exit 2
    seed=${MAKOTO_SEED:-$1/../../../target/toolchain/makoto-seed}
    mkdir "$2/$3"
    COCO_BUILD_LABEL=$3 sh "$1/coco/solver.sh" "$seed" "$2/$3/learn.so" "$4"
)
