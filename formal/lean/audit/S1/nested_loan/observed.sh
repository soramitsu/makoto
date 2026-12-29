#!/usr/bin/env bash
# Release the six destinations with a pinned compiler and re-observe the
# exact serialized witnesses in the locked rebuild.
borrow_tool() (
    cd "$1"
    shift
    export PATH=$job/empty ELAN_HOME=$job/absent KAMOTSU_EVIDENCE_CACHE=off KAMOTSU_JOBS=1
    "$compiler" --message-format json "$@"
)

borrow_package() {
    local name=$1 target=$2
    mkdir -p "$target/src"
    cp "$bundle/s1/nested-indices/$name.mkt" "$target/src/main.mkt"
    : >"$target/src/main.spec.mkt"
    cp "$s1/fixture/Kamotsu.toml" "$target/"
}

observe_index() {
    local name=$1 stage=$job/build/$1 saved=$observed/$1
    local mode dir release clock=0 index=0 file id
    local args=()
    mkdir -p "$stage/events" "$stage/traces" "$saved"
    for mode in ordinary locked; do
        dir=$stage/$mode
        release=$dir/target/release
        borrow_package "$name" "$dir"
        if [[ $mode == locked ]]; then
            cp "$stage/ordinary/Kamotsu.lock" "$dir/"
            args=(--locked)
        fi
        borrow_tool "$dir" build --release --unreviewed ${args[@]+"${args[@]}"} >"$dir/build"
        "$S1_BORROW" release "$dir/build" >"$stage/events/$clock.json"
        clock=$((clock+1))
        borrow_tool "$dir" verify --unreviewed target/release/arith.ofuda target/release/arith >"$dir/verify"
        "$S1_BORROW" verify "$dir/verify" >"$stage/events/$clock.json"
        clock=$((clock+1))
    done
    cmp "$stage/ordinary/Kamotsu.lock" "$dir/Kamotsu.lock"
    diff -qr "$stage/ordinary/target/release" "$release"
    cp -R "$release/." "$saved/"
    cp "$dir/Kamotsu.lock" "$saved/"
    "$S1_BORROW" array "$stage/events" 4 >"$saved/verification.json"
    "$S1_BORROW" evidence "$release/arith.ofuda" >"$stage/evidence"
    while read -r file id; do
        (
            cd "$dir"
            export PATH=$job/empty ELAN_HOME=$job/absent KAMOTSU_EVIDENCE_CACHE=off KAMOTSU_JOBS=1
            export MAKOTO_AUDIT_PACKAGE=$dir MAKOTO_AUDIT_GOAL=$id
            export MAKOTO_AUDIT_EVIDENCE=$release/arith.evidence/$file
            export MAKOTO_AUDIT_TRACE=$stage/traces/$index.json
            "$harness" --ignored --exact native_proof::audit::export </dev/null >/dev/null
        )
        index=$((index+1))
    done <"$stage/evidence"
    "$S1_BORROW" array "$stage/traces" 16 >"$stage/observed"
    gzip -n -9 -c "$stage/observed" >"$stage/compressed"
    "$S1_BORROW" gzip "$stage/compressed" "$stage/observed" "$(uname -s)" >"$saved/observed.json.gz"
    echo "Index ${name#Index} verified twice with identical outputs and observed 16 receipts."
}

# Reconstruct all changed packets both on capture and in archive mode.
# Validate refusal details against the changed Ofuda and changed files.
borrow_edits() {
    local save=$1 i stage release label goal rc
    local cases=$job/controls saved=$observed/Index1
    mkdir -p "$cases"
    for i in 0 1 2 3 4 5; do
        stage=$cases/$i
        release=$stage/target/release
        mkdir "$stage"
        "$S1_BORROW" edit "$observed" "$pins" "$i" >"$stage/request"
        "$S1_LOAN_OBSERVER" observe edit "$stage/request" "$job/blank" >"$stage/packet"
        if [[ $save == 1 ]]; then
            mkdir -p "$release/arith.evidence"
            "$S1_BORROW" install "$saved/arith.evidence" "$stage/packet" "$release" >"$cases/$i.json"
            borrow_package Index1 "$stage"
            cp "$saved/Kamotsu.lock" "$stage/"
            cp "$saved/arith" "$release/"
            rc=0
            borrow_tool "$stage" verify --unreviewed target/release/arith.ofuda target/release/arith \
                >"$stage/diagnostics" || rc=$?
            [[ $rc == 1 ]] || { echo "Unexpected verifier status for case $i" >&2; return 1; }
            goal=$("$S1_BORROW" diagnostics "$cases/$i.json" "$stage/diagnostics")
            echo "Rejected case $i at $goal with K0402."
        else
            "$S1_BORROW" control "$stage/packet" >"$cases/$i.json"
        fi
    done
    "$S1_BORROW" array "$cases" 6 >"$job/controls.json"
    if [[ $save == 1 ]]; then cp "$job/controls.json" "$observed/"; fi
    cmp "$job/controls.json" "$observed/controls.json"
}

capture_borrow() {
    local name
    mkdir "$job/empty" "$observed"
    cp "$compiler" "$job/compiler"
    cp "$harness" "$job/harness"
    compiler=$job/compiler
    harness=$job/harness
    chmod 500 "$compiler" "$harness"
    "$S1_BORROW" tools "$compiler" "$harness" >"$job/initial"
    cmp "$job/initial" "$job/tools"
    for name in Index0 Index1 Index2 Index3 Index4 Index5; do observe_index "$name"; done
    borrow_edits 1
    "$S1_BORROW" tools "$compiler" "$harness" >"$observed/tools.json"
    cmp "$job/initial" "$observed/tools.json"
}

# Keep the independent source, receipt, field-DAG and signed call
# readers as separate processes. Each proof consumes the exact same
# private, hash-bound observation as the corresponding statement.
observe_saved() {
    local k=$1 name=Index$1 stage=$job/Index$1 saved=$observed/Index$1
    local series=$job/Series model=$s1/nested_loan/observer nested=$s1/nested_loan
    local base=$bundle/s1/nested-indices/Index$1
    local i count
    mkdir "$stage"
    "$S1_LOAN_OBSERVER" source "$k" "$nested/main.mkt" "$nested/dispatch.mkt.inc" \
        "$nested/series.mkt.inc" >"$stage/module"
    cmp "$stage/module" "$base.mkt"
    cp "$base.core.json" "$stage/core"
    cp "$base.inventory.json" "$stage/inventory"
    cp "$nested/Definitions.lean.inc" "$stage/definitions"
    cp "$s1/fixture/Kamotsu.toml" "$stage/package"
    "$S1_LOAN_OBSERVER" index "$k" "$model/pins.json" "$series/core.json" \
        "$series/inventory" "$stage/definitions" "$prelude" "$series/main.mkt" \
        "$stage/core" "$stage/inventory"
    "$S1_DATA" ordered-lock "$saved/Kamotsu.lock" >"$stage/lock"
    "$S1_BORROW" expand "$saved/observed.json.gz" >"$stage/traces"
    "$S1_BORROW" prepare "$stage" "$saved" "$pins" "$k" >"$stage/release"
    "$S1_LOAN_OBSERVER" observe release "$stage/release" "$saved/arith" >/dev/null
    count=$("$RECEIPT_IDENTITY" count "$saved/arith.ofuda" "$stage/statements" \
        "$prelude" "$saved/arith.evidence")
    [[ $count == 16 ]] || { echo "Wrong number of $name statements" >&2; return 1; }
    for ((i=0; i<16; i++)); do
        "$S1_LOAN_OBSERVER" observe row "$stage/$i.packet" "$stage/$i.receipt" >/dev/null
    done
    for i in 8 9; do
        "$SCALAR_SOURCES" --field-observe "$stage/$i.trace" "$stage/$i.goal" \
            "$saved/arith.ofuda" "$stage/$i.receipt" "$stage/definitions" "$((i-8))" \
            >"$stage/$i.projected"
    done
    "$S1_BORROW" assemble "$stage" >"$job/$k.json"
    for ((i=0; i<18; i++)); do
        "$KERNEL_CASES" matrix "$stage/$i.matrix" >"$stage/$i.actual"
        "$S1_DATA" observation "$stage/$i.expected" "$stage/$i.actual"
    done
    if (( k )); then
        cmp "$job/Index0/kernel" "$stage/kernel"
    else
        { cat "$stage/kernel"; printf '\n'; } >"$job/frame"
        "$KERNEL_MODEL" pinned "$job/frame" "$root/crates/kamotsu/src/native_proof/kernel.rs" \
            "$job/blank" "$job"
    fi
    "$S1_LOAN_OBSERVER" witness "$name" "$stage/core" "$model/templates/observed.lean.in" \
        >"$stage/witness"
}
