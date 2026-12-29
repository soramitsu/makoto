# Release orchestration for the vector and nested Copy slice audits.
source "$here/scalar_sources/replay.sh"
s1=$here/../S1
templates=$here/scalar_sources/receipts

usage() {
    echo "Usage: $0 [--kamotsu FILE] [--package DIR] [--lean-path DIR] [--lean-bin DIR]"
    if [[ $kind == field ]]; then
        echo '    [--harness FILE] [--output DIR]'
    else
        echo '    [--runner FILE]'
    fi
}

frozen() {
    local digest
    cp "$1" "$work/$2"
    chmod 0555 "$work/$2"
    digest=$(shasum -a 256 "$work/$2" | cut -d' ' -f1)
    printf '%s  %s\n' "$digest" "$work/$2" >> "$work/frozen.sha256"
    echo "Frozen $2 sha256 $digest"
}

setup_slices() {
    kind=$1
    shift
    local compiler= harness= output=
    runner=
    package=
    modules=$formal/.lake/build/lib/lean
    lean_bin=
    while [[ $# -gt 0 ]]; do
        case "$1" in
            --kamotsu) compiler=$2; shift 2 ;;
            --package) package=$(CDPATH='' cd "$2" && pwd -P); shift 2 ;;
            --lean-path) modules=$2; shift 2 ;;
            --lean-bin) lean_bin=$2; shift 2 ;;
            --runner) [[ $kind == vector ]] || return 2; runner=$2; shift 2 ;;
            --harness) [[ $kind == field ]] || return 2; harness=$2; shift 2 ;;
            --output) [[ $kind == field ]] || return 2; output=$2; shift 2 ;;
            -h|--help) usage; exit 0 ;;
            *) usage >&2; exit 2 ;;
        esac
    done
    if [[ -z $lean_bin ]]; then lean_bin=$(dirname "$(cd "$formal" && lake env which lean)"); fi
    lean_bin=$(CDPATH='' cd "$lean_bin" && pwd -P)
    modules=$(CDPATH='' cd "$modules" && pwd -P)
    work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-slices.XXXXXXXX")
    work=$(CDPATH='' cd "$work" && pwd -P)
    trap 'rm -r "$work"' EXIT
    trap 'exit 1' HUP INT TERM
    if [[ -z $compiler ]]; then
        compiler=$(cargo_binary bin build --release --locked --offline -p kamotsu --bin kamotsu)
    fi
    frozen "$compiler" kamotsu
    if [[ $kind == field ]]; then
        if [[ -z $harness ]]; then
            harness=$(cargo_binary lib test --release --locked --offline -p kamotsu --lib --no-run)
        fi
        frozen "$harness" test-harness
        library=$s1/nested_loan
        definitions=$library/Definitions.lean.inc
        pins=$library/observer/pins.json
    else
        select_runner
        library=$s1/loan
        definitions=$templates/Vector.lean.inc
        pins=$s1/nested_loan/observer/regions.json
    fi
    # An archived compiler can verify an old package. Use the checkout's
    # current KAMOTSU for tools which depend on newer standard library APIs.
    if [[ -z ${SCALAR_SOURCES:-} ]]; then
        build_kernel_tool scalar_sources
        SCALAR_SOURCES=$work/scalar_sources/target/debug/scalar_sources
    fi
    if [[ -z ${RECEIPT_IDENTITY:-} ]]; then
        build_kernel_tool receipt_identity
        RECEIPT_IDENTITY=$work/receipt_identity/target/debug/receipt_identity
    fi
    if [[ -z ${KERNEL_MODEL:-} ]]; then
        build_kernel_tool kernel_model
        KERNEL_MODEL=$work/kernel_model/target/debug/kernel_model
    fi
    if [[ $kind == field ]]; then
        if [[ -z ${DAG_REPLAY:-} ]]; then
            build_kernel_tool dag_replay
            DAG_REPLAY=$work/dag_replay/target/debug/dag_replay
        fi
        if [[ -z ${KERNEL_CASES:-} ]]; then
            build_kernel_tool kernel_cases
            KERNEL_CASES=$work/kernel_cases/target/debug/kernel_cases
        fi
    fi
    output=${output:-$work/run}
    mkdir -p "$(dirname "$output")"
    mkdir "$output"
    dir=$(CDPATH='' cd "$output" && pwd -P)
    bash "$here/lowering.sh" "${kind}_slice"
}

observe_slices() {
    local observer=${S1_PRODUCTION_OBSERVER:-}
    if [[ -z $observer ]]; then
        bash "$s1/service/compile-worker.sh" "$work"
        observer=$work/observe
    fi
    cp "$library/main.mkt" "$dir/main.mkt"
    : > "$dir/main.spec.mkt"
    "$observer" "$dir" "$dir" --aggregate
}

stage() {
    mkdir -p "$1/src"
    cp "$s1/fixture/Kamotsu.toml" "$1/"
    cp "$dir/main.mkt" "$dir/main.spec.mkt" "$1/src/"
}

# The package release and verification must have no path to Lean or elan.
native_slice() (
    cd "$1"
    shift
    env -i PATH="$work/empty" HOME="$work" ELAN_HOME="$work/absent" KAMOTSU_EVIDENCE_CACHE=off \
        KAMOTSU_JOBS=1 "$work/kamotsu" "$@"
)

verify_slice() {
    cmp "$1/src/main.mkt" "$dir/main.mkt"
    cmp "$1/src/main.spec.mkt" "$dir/main.spec.mkt"
    local release=$1/target/release/arith
    native_slice "$1" verify --unreviewed "$release.ofuda" "$release"
}

release_slices() {
    observe_slices
    if [[ -z $package ]]; then
        package=$dir/fixture
        stage "$package"
        native_slice "$package" build --release --unreviewed
    fi
    verify_slice "$package"
    if [[ $kind == field ]]; then
        stage "$dir/locked"
        cp "$package/Kamotsu.lock" "$dir/locked/"
        native_slice "$dir/locked" build --release --unreviewed --locked
        verify_slice "$dir/locked"
        cmp "$package/Kamotsu.lock" "$dir/locked/Kamotsu.lock"
        diff -r "$package/target/release/" "$dir/locked/target/release/"
        package=$dir/locked
        echo 'Verified byte-identical locked Copy release and all ten receipts.'
    fi
    archive=$package/target/release/arith.ofuda
    bundle=$package/target/release/arith.evidence
    "$SCALAR_SOURCES" --slice-inventory "$dir/inventory.json" "$archive" "$dir/core.json" "$dir/definitions.txt" \
        "$definitions" "$pins" "$kind" > "$work/statements.json"
    "$RECEIPT_IDENTITY" receipt "$archive" "$work/statements.json" "$formal/Makoto/Prelude.lean" "$bundle"
}

pinned_kernel() {
    "$KERNEL_MODEL" pinned "$1" "$root/crates/kamotsu/src/native_proof/kernel.rs" "$templates/Header.lean.in" "$dir"
}

replay_slices() (
    local name
    cd "$dir"
    export LEAN_PATH=$dir:$modules:$formal/.lake/build/lib/lean PATH=$lean_bin:$PATH
    for name in Matched "$@"; do
        echo "Checking $name"
        "$lean_bin/lean" -j1 -s 131072 -DwarningAsError=true -o "$name.olean" "$name.lean"
        "$lean_bin/leanchecker" "$name"
    done
    shasum -a 256 -c "$work/frozen.sha256" > /dev/null
)

# Call only after receipt_identity has verified every object address.
select_obligation() {
    goal=$(jq -er --argjson i "$1" '.obligations[$i].id' "$archive")
    hash=$(jq -er --argjson i "$1" '.obligations[$i].goal' "$archive")
    address=$(jq -er --argjson i "$1" '.obligations[$i].evidence' "$archive")
    [[ $address =~ ^sha256:[0-9a-f]{64}$ ]] || return 1
    evidence=$bundle/${address#sha256:}
    bytes=$(wc -c < "$evidence" | tr -d ' ')
}
