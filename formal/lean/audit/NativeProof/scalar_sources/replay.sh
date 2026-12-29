# Shared orchestration for mixed_receipt.sh and bounds_receipt.sh.
# Makoto regenerates the raw terms and checks the identities and calls.
formal=$(CDPATH='' cd "$here/../.." && pwd -P)
root=$(CDPATH='' cd "$formal/../.." && pwd -P)
fixtures=$here/scalar_sources/receipts
source "$here/core_decoder/build.sh"

cargo_binary() (
    local kind=$1
    shift
    cd "$root"
    cargo "$@" --message-format=json-render-diagnostics |
        jq -ser --arg kind "$kind" '
            [.[] | select(.target.kind == [$kind] and .executable) | .executable]
            | if length == 1 then .[0] else error("missing unique Cargo executable") end'
)

setup_receipts() {
    local compiler= harness= help
    lean_bin=
    modules=$formal/.lake/build/lib/lean
    while [[ $# -gt 0 ]]; do
        case "$1" in
            --kamotsu) compiler=$2; shift 2 ;;
            --harness) harness=$2; shift 2 ;;
            --lean-bin) lean_bin=$2; shift 2 ;;
            --lean-path) modules=$2; shift 2 ;;
            -h|--help) echo "Usage: $0 [--kamotsu FILE] [--harness FILE] [--lean-bin DIR] [--lean-path DIR]"; exit 0 ;;
            *) echo "Unknown option $1" >&2; exit 2 ;;
        esac
    done
    if [[ -z $lean_bin ]]; then lean_bin=$(dirname "$(cd "$formal" && lake env which lean)"); fi
    lean_bin=$(CDPATH='' cd "$lean_bin" && pwd -P)
    modules=$(CDPATH='' cd "$modules" && pwd -P)
    work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-scalar-receipt.XXXXXXXX")
    work=$(CDPATH='' cd "$work" && pwd -P)
    trap 'rm -r "$work"' EXIT
    trap 'exit 1' HUP INT TERM
    if [[ ${execution_kind:-} == branch && -n ${qualified:-} ]]; then return 0; fi
    if [[ -z $compiler ]]; then
        compiler=$(cargo_binary bin build --release --locked --offline -p kamotsu --bin kamotsu)
    fi
    if [[ -z $harness ]]; then
        harness=$(cargo_binary lib test --locked --offline -p kamotsu --lib --no-run)
    fi
    cp "$compiler" "$work/kamotsu"
    cp "$harness" "$work/observer"
    help=$("$work/kamotsu" --help 2>&1)
    flag=
    if [[ $help =~ (^|[[:space:]])--unreviewed([[:space:]]|$) ]]; then flag=--unreviewed; fi
    KAMOTSU=${KAMOTSU:-$work/kamotsu}
    if [[ ${execution_kind:-} == loop ]]; then return 0; fi
    if [[ -z ${SCALAR_SOURCES:-} ]]; then
        build_kernel_tool scalar_sources
        SCALAR_SOURCES=$work/scalar_sources/target/debug/scalar_sources
    fi
    if [[ -z ${DAG_REPLAY:-} ]]; then
        build_kernel_tool dag_replay
        DAG_REPLAY=$work/dag_replay/target/debug/dag_replay
    fi
    if [[ -z ${RECEIPT_IDENTITY:-} ]]; then
        build_kernel_tool receipt_identity
        RECEIPT_IDENTITY=$work/receipt_identity/target/debug/receipt_identity
    fi
    if [[ -z ${KERNEL_MODEL:-} ]]; then
        build_kernel_tool kernel_model
        KERNEL_MODEL=$work/kernel_model/target/debug/kernel_model
    fi
    if [[ -z ${KERNEL_CASES:-} ]]; then
        build_kernel_tool kernel_cases
        KERNEL_CASES=$work/kernel_cases/target/debug/kernel_cases
    fi
}

native_release() {
    env -i PATH=/usr/bin:/bin:/usr/sbin:/sbin HOME="$work" KAMOTSU_EVIDENCE_CACHE=off "$work/kamotsu" "$@"
}

check_false_edit() {
    local dir=$1 goal=$2
    local status=0
    mkdir -p "$dir/changed/src"
    cp "$dir/mixedcheck/Kamotsu.toml" "$dir/changed/"
    sed 's/+ 1/- 1/' "$dir/mixedcheck/src/main.mkt" > "$dir/changed/src/main.mkt"
    native_release --package "$dir/changed" check > "$dir/false.log" 2>&1 || status=$?
    if [[ $status != 1 ]] || ! grep -Fq "open obligation \`$goal\`" "$dir/false.log"; then
        cat "$dir/false.log" >&2
        echo "The changed assertion must fail ordinary compilation" >&2
        exit 1
    fi
}

check_lift() {
    local dir=$1 case_name=$2
    local mutation
    local edits=('.statement += "\n"' '.mixedSource.claim |= [.[0],.[1],.[3],.[2]]'
        '.mixedSource.binders[0][1] = "Prop"')
    if [[ $case_name != bounds ]]; then
        edits+=('.mixedSource.hyps |= reverse' '.mixedSource.spellings |= reverse')
    fi
    if [[ $case_name == guarded ]]; then
        edits+=('(.mixedSource.hyps[] | select(.[3][1]? == ["Const","decide"]) | .[3][1][1]) = "Makoto.toBool"')
    fi
    for mutation in "${edits[@]}"; do
        jq -c "$mutation" "$dir/trace.json" > "$dir/change.json"
        if "$SCALAR_SOURCES" --mixed "$dir/change.json" > /dev/null 2>&1; then
            echo "Accepted changed mixed source for $case_name ($mutation)" >&2
            exit 1
        fi
    done
}

prepare_receipt() {
    local dir=$1 case_name=$2 goal=$3 archive=$4 data=$5
    local method=direct n i
    if [[ $case_name == bounds ]]; then method=bounds; fi
    mkdir "$dir/MakotoPkg"
    n=$("$DAG_REPLAY" stage "$dir" "$goal" "$method")
    "$KERNEL_MODEL" pinned "$dir/frame" "$root/crates/kamotsu/src/native_proof/kernel.rs" "$fixtures/Header.lean.in" "$dir"
    for ((i=0;i<n;i++)); do "$KERNEL_CASES" matrix "$dir/rows-$i" > "$dir/call-$i"; done
    "$SCALAR_SOURCES" --receipt "$case_name" "$dir" "$fixtures" "$archive" "$dir/inventory.json" "$data"
    check_lift "$dir" "$case_name"
}

qualify_receipt() (
    local case_name=$1 goal=$2 dir=$work/$1
    local package=mixedcheck name id data bytes i status=0
    local proofs=(Source Matched Receipt)
    if [[ $case_name == bounds ]]; then package=residue; proofs=(Matched Bounds); fi
    local pkg=$dir/$package release=$dir/$package/target/release/$package
    mkdir "$dir"
    cd "$dir"
    native_release new "$package"
    cp "$fixtures/$case_name.mkt.in" "$pkg/src/main.mkt"
    if [[ $case_name != bounds ]]; then
        native_release --package "$pkg" check
        check_false_edit "$dir" "$goal"
        native_release --package "$pkg" build --release $flag --native-proofs
    else
        native_release --package "$pkg" build --release $flag
    fi
    native_release --package "$pkg" verify $flag "$release.ofuda" "$release"
    unset MAKOTO_AUDIT_GOAL MAKOTO_AUDIT_EVIDENCE MAKOTO_AUDIT_GOALS MAKOTO_AUDIT_SELECTOR
    export MAKOTO_AUDIT_PACKAGE=$pkg MAKOTO_AUDIT_TRACE=$dir/inventory.json
    "$work/observer" --exact native_proof::audit::export_identity_inventory --ignored
    "$RECEIPT_IDENTITY" receipt "$release.ofuda" "$dir/inventory.json" "$formal/Makoto/Prelude.lean" "$release.evidence"
    id=$(jq -er --arg goal "$goal" '[.obligations[] | select(.id==$goal) | .evidence] |
        if length == 1 and (.[0] | test("^sha256:[0-9a-f]{64}$")) then .[0][7:] else error("missing receipt") end' "$release.ofuda")
    data=$release.evidence/$id
    export MAKOTO_AUDIT_GOAL=$goal MAKOTO_AUDIT_EVIDENCE=$data MAKOTO_AUDIT_TRACE=$dir/trace.json
    "$work/observer" --ignored --exact native_proof::audit::export
    prepare_receipt "$dir" "$case_name" "$goal" "$release.ofuda" "$data"
    export PATH=$lean_bin:$PATH LEAN_PATH=$dir:$modules:$formal/.lake/build/lib/lean
    for name in "${proofs[@]}"; do
        "$lean_bin/lean" -j2 -DwarningAsError=true -o "$name.olean" "$name.lean"
        "$lean_bin/leanchecker" "$name"
    done
    bytes=$(wc -c < "$data" | tr -d ' ')
    if [[ $case_name == bounds ]]; then
        sed 's/< 7/< 6/' "$fixtures/bounds.mkt.in" > "$pkg/src/main.mkt"
        native_release --package "$pkg" build --release $flag > "$dir/false.log" 2>&1 || status=$?
        if [[ $status == 0 ]] || ! grep -Fq "$goal" "$dir/false.log"; then
            cat "$dir/false.log" >&2
            echo 'The false remainder bound must reopen the assertion' >&2
            exit 1
        fi
        echo "Replayed $goal from $bytes canonical bytes and checked its false edit at x = -1."
    else
        local binders
        binders=$(jq -r '.mixedSource.binders | map(.[0] | tostring) | join(", ")' "$dir/trace.json")
        echo "Verified $goal from $bytes canonical bytes with original binder IDs [$binders], and the observed checker. Raw Ukehi terms matched the canonical statement, goal digest and replay base. Changed declarations, operands, statement and evidence bytes refused."
    fi
)
