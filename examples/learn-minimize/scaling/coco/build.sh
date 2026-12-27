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

coco_stage() (
    set -eu
    mkdir -p "$2/minimize"
    cp "$1/minimize.rs" "$2/"
    for file in "$1"/minimize/*.rs; do
        [ -f "$file" ] || continue
        if [ "${file##*/}" != tests.rs ]; then cp "$file" "$2/minimize/"; fi
    done
)

# Mirror the original relative module layout even for an older solver.
# The optional fifth argument selects the old integer grid bridge.
coco_solver() (
    set -eu
    tree=$2/$3
    mkdir "$tree"
    bridge=$tree/examples/learn-minimize/scaling/bridge.rs
    mkdir -p "${bridge%/*}"
    case ${5:-box} in
        legacy) cp "$1/recovery/bridge.rs" "$bridge" ;;
        box) cp "$1/bridge.rs" "$bridge" ;;
        *) exit 2 ;;
    esac
    src=$tree/crates/makoto-learn/src
    coco_stage "$4" "$src"
    for file in "$src/minimize.rs" "$src"/minimize/*.rs; do
        [ -f "$file" ] || continue
        if [ -n "${MAKOTO_SCALE_RESULTS:-}" ]; then
            digest=$("$MAKOTO_SCALE_RESULTS" 3 "$file")
        else
            digest=$(shasum -a 256 < "$file")
            digest=${digest%% *}
        fi
        printf '%s %s SHA-256 %s\n' "$3" "${file#"$src"/}" "$digest"
    done
    rustc --edition=2021 --crate-type=cdylib -O "$bridge" -o "$tree/learn.so"
)
