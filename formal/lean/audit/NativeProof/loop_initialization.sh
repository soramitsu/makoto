#!/usr/bin/env bash
# Compare the independent truth table against the actual Rust transfers
# and their Lean model. A stored recording is checked without executing it.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
root=$(cd "$here/../../../.." && pwd -P)
data=$here/loop_audit
usage() { echo "usage: $0 (--out DIR | --archive DIR)"; }
case "${1:-}" in
    --out|--archive) [[ $# == 2 && -n $2 ]] || { usage >&2; exit 2; } ;;
    -h|--help) usage; exit 0 ;;
    *) usage >&2; exit 2 ;;
esac
. "$data/build.sh"
bash "$here/loop_cut.sh" >&2
mkdir "$work/expected"
recording=$work/expected
"$LOOP_AUDIT" probe "$root/crates/ukehi/src/symex/initialization.rs" "$data/probe.rs.in" > "$recording/probe.rs"
"$LOOP_AUDIT" rows > "$recording/rows.txt"
cp "$data/Probe.lean.in" "$recording/Probe.lean"
if [[ $1 == --out ]]; then
    [[ ! -e $2 ]] || { echo "output already exists" >&2; exit 1; }
    (
        cd "$work"
        export LEAN_PATH=$work
        cp expected/{Probe.lean,probe.rs} .
        "${RUSTC:-rustc}" --edition=2021 -Adead_code probe.rs -o probe
        mkdir -p audit/NativeProof
        for unit in LoopCutSource LoopCut LoopInitialization; do
            rel=audit/NativeProof/$unit
            cp "$here/$unit.lean" "$rel.lean"
            lean -j1 -DwarningAsError=true -o "$rel.olean" "$rel.lean" >> expected/axioms.txt
            leanchecker "audit.NativeProof.$unit" > "$unit.check"
        done
        ./probe > rust.rows
        lean --run Probe.lean > lean.rows
        cmp expected/rows.txt rust.rows
        cmp expected/rows.txt lean.rows
    )
else
    for file in probe.rs Probe.lean rows.txt; do cmp "$recording/$file" "$2/$file"; done
    recording=$(cd "$2" && pwd -P)
    # These four archived inputs remain data. Use the exact publication
    # bytes to reproduce the original seal independently of the new one.
    prefix=formal/lean/audit/NativeProof
    mkdir "$work/reviewed"
    git -C "$root" archive dd9e59ed110400b330c935c16e287d1cfd8b60ffb71cf1cd9c77e0a72ba24156 \
        "$prefix"/{LoopInitialization.lean,LoopCut.lean,LoopCutSource.lean,loop_cut.py} | tar -xf - -C "$work/reviewed"
    archive=$("$LOOP_AUDIT" history "$work/reviewed/$prefix" "$recording")
    [[ $archive == 0f1e640b9717e73d980d67b996c6eb2a8b30f9a12c66165778ce3c66de8eb342 ]] ||
        { echo "different historical mask proof" >&2; exit 1; }
fi
"$LOOP_AUDIT" seal "$here" "$recording" > "$work/seal"
printf 'Compared 162 initialization rows %s\n' "$(<"$work/seal")"
cmp "$work/seal" "$data/current.sha256"
if [[ $1 == --out ]]; then
    mkdir -p "$(dirname "$2")"
    mkdir -- "$2"
    cp "$recording"/{probe.rs,rows.txt,Probe.lean,axioms.txt} "$2/"
fi
