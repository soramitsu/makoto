#!/usr/bin/env bash
# Compare the independent truth table against the initialization masks of the
# obligation generator and their Lean model. A stored recording is checked
# without executing it. A recording with probe.rs is one of revision 48cecfbf
# or older, which observed the Rust generator.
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
. "$here/production/tools.sh"
masks=$root/toolchain/obligations/ob_init.mkt
bash "$here/loop_cut.sh" >&2
mkdir "$work/expected"
recording=$work/expected
cat "$masks" "$here/production/initialization.mkt.in" > "$recording/probe.mkt"
"$LOOP_AUDIT" rows > "$recording/rows.txt"
cp "$data/Probe.lean.in" "$recording/Probe.lean"
if [[ $1 == --out ]]; then
    [[ ! -e $2 ]] || { echo "output already exists" >&2; exit 1; }
    (
        cd "$work"
        export LEAN_PATH=$work
        cp expected/Probe.lean .
        # Copy 0 is the module of this checkout, the others have one change.
        cp expected/probe.mkt init_0.mkt
        copies=1
        while IFS=$'\t' read -r key before after <&4; do
            production_change "$masks" "$before" "$after" > "init_$copies.mkt"
            cat "$here/production/initialization.mkt.in" >> "init_$copies.mkt"
            keys[copies]=$key
            copies=$((copies + 1))
        done 4< "$data/changes.tsv"
        [[ $copies == 6 ]] || exit 1
        modules=()
        {
            echo 'fn run() -> Option<()> uses alloc, env, io {'
            echo '    let copy = std::decimal::argument(1,9)?;'
            for (( i = 0; i < copies; i++ )); do
                echo "    if copy == $i { let rows = init_$i::mask_rows()?; print_bytes(&rows); return Some(()); }"
            done
            echo '    None'
            echo '}'
            echo 'fn main() -> u8 uses alloc, env, io { let done = run(); match done { Some(_) => 0, None => 1, } }'
        } > driver.mkt
        for (( i = 0; i < copies; i++ )); do modules+=("init_$i=$work/init_$i"); done
        seed=$(production_seed)
        MAKOTO_SEED=$seed sh "$here/production/build.sh" driver.mkt probe "${modules[@]}" >&2
        ./probe 0 > makoto.rows
        cmp expected/rows.txt makoto.rows
        for (( i = 1; i < copies; i++ )); do
            ./probe "$i" > changed.rows
            [[ $(wc -l < changed.rows) -eq 162 ]] || exit 1
            if cmp -s expected/rows.txt changed.rows; then
                echo "The change ${keys[i]} was not detected" >&2
                exit 1
            fi
        done
        echo "Distinguished $((copies - 1)) changed copies of the masks."
        mkdir -p audit/NativeProof
        for unit in LoopCutSource LoopCut LoopInitialization; do
            rel=audit/NativeProof/$unit
            cp "$here/$unit.lean" "$rel.lean"
            lean -j1 -DwarningAsError=true -o "$rel.olean" "$rel.lean" >> expected/axioms.txt
            leanchecker "audit.NativeProof.$unit" > "$unit.check"
        done
        lean --run Probe.lean > lean.rows
        cmp expected/rows.txt lean.rows
    )
elif [[ -e $2/probe.rs ]]; then
    for file in Probe.lean rows.txt; do cmp "$recording/$file" "$2/$file"; done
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
    printf 'Matched the recording of the Rust generator %s\n' "$archive"
    exit 0
else
    for file in probe.mkt Probe.lean rows.txt; do cmp "$recording/$file" "$2/$file"; done
    recording=$(cd "$2" && pwd -P)
fi
"$LOOP_AUDIT" seal "$here" "$recording" > "$work/seal"
printf 'Compared 162 initialization rows %s\n' "$(<"$work/seal")"
cmp "$work/seal" "$data/current.sha256"
if [[ $1 == --out ]]; then
    mkdir -p "$(dirname "$2")"
    mkdir -- "$2"
    cp "$recording"/{probe.mkt,rows.txt,Probe.lean,axioms.txt} "$2/"
fi
