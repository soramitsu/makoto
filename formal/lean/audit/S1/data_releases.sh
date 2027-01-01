#!/usr/bin/env bash
# Process boundary for the three direct-certificate releases. The original
# Ofuda determines which evidence is passed to the independent observer.

# Freeze the sources of the toolchain and build it there. The two parts of the
# audits hold the Core of the arithmetic checker and the build of the observer.
build_tools() (
    seed=$(production_compiler)
    mkdir -p "$compiler"
    (
        cd "$source_root"
        tool_sources "$source_root" >"$job/listed"
        {
            grep -v '^toolchain/\|^std/' "$job/listed"
            printf '%s\n' std toolchain formal/lean/audit/NativeProof/production \
                formal/lean/audit/NativeProof/scalar_sources/fixture/core.json
        } >"$job/copied"
        tar -cf - -T "$job/copied"
    ) | (cd "$compiler" && tar -xf -)
    cd "$compiler"
    JOBS=2 sh toolchain/driver/build.sh "$seed" "$compiler/target/release"
)

release_data() {
    local name=$1 out=$archive/$1 pkg=$work/packages/$1
    local folder=$pkg/target/release logs=$job/$1
    mkdir -p "$out" "$pkg/src" "$logs"
    "$S1_DATA" package "$templates" "$name" "$pkg"
    data_native "$pkg" "$release/kamotsu" build --release --unreviewed --native-proofs \
        >"$logs/build" 2>&1 || { tail -c 3000 "$logs/build" >&2; return 1; }
    data_native "$pkg" "$release/kamotsu" verify --unreviewed "$folder/$name.ofuda" "$folder/$name" \
        >"$logs/verify" 2>&1 || { tail -c 3000 "$logs/verify" >&2; return 1; }
    data_native "$pkg" "$release/makotoc" emit-core . >"$logs/emitted"
    "$S1_DATA" emitted "$logs/emitted" >"$out/core.json"
    cp "$folder/$name.ofuda" "$out/ofuda.json"
    "$S1_DATA" released "$folder/$name.evidence" "$out" >"$logs/ids"
    same_build "$pkg/Kamotsu.lock" "$archive/toolchain.json"
    export_traces "$pkg" "$out" "$logs/ids"
}

false_contract() {
    local name=$1 key=$2 pkg=$work/false/$1 rc=0
    mkdir -p "$pkg/src"
    "$S1_DATA" negative "$templates" "$name" "$pkg"
    data_native "$pkg" "$release/kamotsu" check >"$pkg/out" 2>"$pkg/log" || rc=$?
    [[ $rc == 1 ]] || { echo "Unexpected compiler status for $name" >&2; return 1; }
    "$S1_DATA" left-open "$key" "$pkg/log" >>"$job/contracts"
}

capture_data() {
    local name release
    mkdir -p "$archive/corpus"
    tool_inventory "$source_root" "$archive/toolchain.json"
    if [[ ! $compiler ]]; then compiler=$work/source; build_tools; fi
    compiler=$(cd "$compiler" && pwd -P)
    release=$compiler/target/release/bin
    source_inventory "$compiler" "$archive/toolchain.json" "$job/compiler"
    build_replay
    for name in steps product chain; do release_data "$name"; done
    false_contract twice main::twice#s8.postcondition.1
    false_contract product main::product#s13.postcondition.1
    false_contract next main::next#s0.overflow.1
    # The corpus has the obligations of the Makoto modules of the same tree.
    OPTIMIZE=${OPTIMIZE:--O2} sh "$here/observers/build.sh" \
        "$(production_compiler)" "$job/programs" programs "$source_root"
    "$job/programs" "$archive/corpus" "$here/observers/programs.txt"
}

steps_sources() {
    local dir=$job/steps
    mkdir -p "$job/modules"
    "$S1_PRODUCT" --steps-source "$dir/traces" "$dir/core" "$proofs/steps.lean.in" \
        >"$job/modules/DataCertSteps.lean"
    "$S1_PRODUCT" --steps-calls "$dir/traces" "$proofs/calls.lean.in" \
        >"$job/modules/DataCertCalls.lean"
    "$S1_PRODUCT" --steps-moves "$dir/traces" "$proofs/moves.lean.in" \
        >"$job/modules/DataCertMoves.lean"
}

observe_data() {
    local name module
    for name in steps product chain; do
        mkdir -p "$job/$name"
        observe_archive "$archive" "$name" "$job/$name"
        "$S1_DATA" coverage "$job/$name" >"$job/$name/coverage"
        "$S1_DATA" transcript "$name" "$job/$name/traces" >"$job/$name/want"
        "$S1_PRODUCT" --questions "$job/$name/traces" >"$job/$name/questions"
        if [[ $fresh == 1 ]]; then cp "$job/$name/questions" "$archive/$name/goals.txt"; fi
        cmp "$job/$name/questions" "$archive/$name/goals.txt"
    done
    steps_sources
    for module in DataCertSteps DataCertCalls DataCertMoves; do
        cmp "$job/modules/$module.lean" "$here/$module.lean" || {
            echo 'Release changed. Inspect the data before regenerating with --data.' >&2; return 1;
        }
    done
    checked_kernel "$job/steps"
    cp "$job/steps/checker" "$job/modules/DataCertMatched.lean"
    "$S1_PRODUCT" --steps-evidence "$job/steps/base" "$job/steps/receipts" "$proofs/evidence.lean.in" \
        >"$job/modules/DataCertEvidence.lean"
}
