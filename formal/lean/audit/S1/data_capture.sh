#!/usr/bin/env bash
# Run only the requested frozen toolchain. Bind the inventory of its sources
# to the source tree before passing any observed witness to the replay.
# PROOF_OBSERVE shows what the replay of the production checker computes. It
# comes from the sources of the same toolchain.
build_replay() {
    PROOF_OBSERVE=$job/proof-observe MAKOTOC=$release/makotoc
    export PROOF_OBSERVE MAKOTOC
    MAKOTO_SEED=$(production_compiler) sh "$compiler/toolchain/nativeproof/observe/build.sh" "$PROOF_OBSERVE" >&2
}

production_compiler() {
    local seed=${MAKOTO_SEED:-$root/target/toolchain/makoto-seed}
    case $seed in /*) ;; *) seed=$PWD/$seed ;; esac
    printf '%s\n' "$seed"
}

# The paths of the toolchain sources in a tree, one on a line. Its own build
# script names them. It gets no compiler here, so it ends after the list.
tool_sources() {
    rm -f "$job/hashes"
    MAKOTO_INVENTORY=$job/hashes sh "$1/toolchain/commands/build.sh" /usr/bin/false "$job/no-program" \
        >"$job/listing" 2>&1 || true
    [[ -s $job/hashes ]] || { tail -n 5 "$job/listing" >&2; return 1; }
    cut -c67- "$job/hashes"
}

# The inventory of the toolchain in a tree. The driver reads each file again.
tool_inventory() {
    tool_sources "$1" >"$job/listed"
    "$S1_DATA" sources "$1" "$job/listed" >"$2"
}

source_inventory() {
    local source=$1 candidate=$2 dest=$3
    tool_sources "$source" >"$job/listed"
    "$S1_DATA" inventory "$source" "$job/listed" "$candidate" >"$dest"
}

# The lock of a package names the build of its toolchain. Require the one of
# this inventory.
same_build() {
    "$S1_DATA" lock "$1" >"$job/lock"
    printf '%s\0' "$2" >"$job/paths"
    "$S1_DATA" select "$job/lock" "$job/paths" | cmp - "$2"
}

data_native() (
    cd "$1"
    shift
    env -i PATH=/usr/bin:/bin:/usr/sbin:/sbin HOME="$HOME" TMPDIR="${TMPDIR:-/tmp}" \
        KAMOTSU_EVIDENCE_CACHE=off "$@"
)

# The observer receives the exact bytes chosen by the proof run.
# Keep only the audited fields and require one unchanged kernel.
export_traces() {
    local package=$1 out=$2 ids=$3 id i=0
    local run=$job/export-${out##*/}
    mkdir "$run"
    "$S1_DATA" checker "$package/Kamotsu.lock" >"$run/build"
    while IFS= read -r id; do
        mkdir "$run/$i"
        sh "$root/toolchain/nativeproof/observe/observe.sh" replay --output "$run/$i/trace" \
            --package "$package" --goal "$id" --evidence "$out/$i.cert" --build "$(cat "$run/build")" \
            </dev/null >"$run/$i/log" 2>&1 || { tail -c 3000 "$run/$i/log" >&2; return 1; }
        "$S1_DATA" trace "$run/$i/trace" "$run/$i" >"$out/$i.goal.json"
        if [[ -e $archive/kernel.json ]]; then cmp "$archive/kernel.json" "$run/$i/kernel"
        else cp "$run/$i/kernel" "$archive/kernel.json"
        fi
        i=$((i+1))
    done <"$ids"
}

prove_product() {
    local package=$work/package out=$archive/product release=$compiler/target/release/bin
    mkdir -p "$package/src" "$out"
    "$S1_DATA" package "$templates" product "$package"
    build_replay
    (
        cd "$package"
        env -i PATH=/usr/bin:/bin HOME="$HOME" KAMOTSU_EVIDENCE_CACHE="$work/cache" \
            "$release/kamotsu" prove --native-proofs --report "$out/report.json"
    ) >"$job/prove" 2>&1 || { tail -c 3000 "$job/prove" >&2; return 1; }
    cp "$package/Kamotsu.lock" "$out/"
    tool_inventory "$compiler" "$archive/toolchain.json"
    same_build "$out/Kamotsu.lock" "$archive/toolchain.json"
    data_native "$package" "$release/makotoc" emit-core . >"$job/emitted"
    "$S1_DATA" emitted "$job/emitted" >"$out/core.json"
    "$S1_DATA" jobs "$work/cache" "$out" >"$job/ids"
    export_traces "$package" "$out" "$job/ids"
}
