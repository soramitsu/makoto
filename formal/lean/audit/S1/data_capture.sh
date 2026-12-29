#!/usr/bin/env bash
# Run only the requested frozen toolchain. Bind its Cargo inventory to
# the source tree before passing any observed witness to the replay.
select_harness() {
    local release=$1 path
    local matches=()
    for path in "$release"/deps/kamotsu-*; do
        [[ -f $path && ${path##*/} != *.* ]] || continue
        if LC_ALL=C grep -aFq 'native_proof::audit::export' "$path"; then matches+=("$path"); fi
    done
    (( ${#matches[@]} == 1 )) || { echo 'Expected one Kamotsu audit test harness' >&2; return 1; }
    harness=${matches[0]}
}

source_inventory() {
    local source=$1 candidate=$2 dest=$3
    (
        cd "$source"
        find Cargo.toml Cargo.lock crates std formal/lean formal/saniwa \
            -name '.*' -prune -o -type f -print0
    ) >"$job/files"
    "$S1_DATA" inventory "$source" "$job/files" "$candidate" >"$dest"
}

data_native() (
    cd "$1"
    shift
    env -i PATH=/usr/bin:/bin:/usr/sbin:/sbin HOME="$HOME" TMPDIR="${TMPDIR:-/tmp}" \
        KAMOTSU_EVIDENCE_CACHE=off "$@"
)

# The real harness receives the exact bytes chosen by the proof run.
# Keep only the audited fields and require one unchanged kernel.
export_traces() {
    local package=$1 out=$2 ids=$3 id i=0
    local run=$job/export-${out##*/}
    mkdir "$run"
    while IFS= read -r id; do
        mkdir "$run/$i"
        data_native "$work" MAKOTO_AUDIT_PACKAGE="$package" MAKOTO_AUDIT_GOAL="$id" \
            MAKOTO_AUDIT_EVIDENCE="$out/$i.cert" MAKOTO_AUDIT_TRACE="$run/$i/trace" \
            "$harness" --ignored --exact native_proof::audit::export </dev/null >"$run/$i/log" ||
            { tail -c 3000 "$run/$i/log" >&2; return 1; }
        "$S1_DATA" trace "$run/$i/trace" "$run/$i" >"$out/$i.goal.json"
        if [[ -e $archive/kernel.json ]]; then cmp "$archive/kernel.json" "$run/$i/kernel"
        else cp "$run/$i/kernel" "$archive/kernel.json"
        fi
        i=$((i+1))
    done <"$ids"
}

prove_product() {
    local package=$work/package out=$archive/product release=$compiler/target/release
    local harness candidate
    mkdir -p "$package/src" "$out"
    "$S1_DATA" package "$templates" product "$package"
    select_harness "$release"
    (
        cd "$package"
        env -i PATH=/usr/bin:/bin HOME="$HOME" KAMOTSU_EVIDENCE_CACHE="$work/cache" \
            "$release/kamotsu" prove --native-proofs --report "$out/report.json"
    ) >"$job/prove" 2>&1 || { tail -c 3000 "$job/prove" >&2; return 1; }
    cp "$package/Kamotsu.lock" "$out/"
    "$S1_DATA" lock "$out/Kamotsu.lock" >"$job/lock"
    for candidate in "$release"/build/kamotsu-*/out/toolchain_sources.json; do
        if [[ -f $candidate ]]; then printf '%s\0' "$candidate"; fi
    done >"$job/paths"
    "$S1_DATA" select "$job/lock" "$job/paths" >"$job/candidate"
    source_inventory "$compiler" "$job/candidate" "$archive/toolchain.json"
    data_native "$package" "$release/makotoc" emit-core . >"$job/emitted"
    "$S1_DATA" emitted "$job/emitted" >"$out/core.json"
    "$S1_DATA" jobs "$work/cache" "$out" >"$job/ids"
    export_traces "$package" "$out" "$job/ids"
}
