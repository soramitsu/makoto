#!/usr/bin/env bash
# Build one control in an isolated package and require a located open
# obligation for each false assertion. Keep Lean outside the compiler PATH.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
root=$(cd "$here/../../../.." && pwd -P)
data=$here/loop_audit
usage() { echo "usage: $0 [--kamotsu PATH]"; }
case "${1:-}" in
    --kamotsu) [[ $# == 2 && -n $2 ]] || { usage >&2; exit 2; }; compiler=$2 ;;
    -h|--help) usage; exit 0 ;;
    "") [[ $# == 0 ]] || { usage >&2; exit 2; }
        (cd "$root" && cargo build --release --locked --offline -p kamotsu --bin kamotsu)
        target=${CARGO_TARGET_DIR:-target}
        if [[ $target != /* ]]; then target=$root/$target; fi
        compiler=$target/release/kamotsu ;;
    *) usage >&2; exit 2 ;;
esac
. "$data/build.sh"
cp "$compiler" "$work/kamotsu"
compiler=$work/kamotsu
help=$("$compiler" --help 2>&1)
flags=()
if [[ $help =~ [[:space:]]--unreviewed[[:space:]] ]]; then flags+=(--unreviewed); fi
codes=$root/crates/kamotsu/src/codes.rs
invoke() {
    local want=$1 status=0
    shift
    env ELAN_HOME="$pkg/no-elan" KAMOTSU_EVIDENCE_CACHE=off PATH=/usr/bin:/bin \
        "$compiler" --message-format json --package "$pkg" "$@" >"$work/messages" 2>"$work/err" || status=$?
    if [[ $status != "$want" ]]; then cat "$work/messages" "$work/err" >&2; exit 1; fi
    "$LOOP_AUDIT" messages "$work/messages"
}
for i in {0..7}; do
    pkg=$work/case$i
    mkdir -p "$pkg/src"
    cp "$data/case.toml.in" "$pkg/Kamotsu.toml"
    args=("$data/cases.json" "$data/case.mkt.in" "$i")
    "$LOOP_AUDIT" program "${args[@]}" > "$pkg/src/main.mkt"
    invoke 0 audit
    "$LOOP_AUDIT" ledger "$work/messages" "$codes"
    label=$("$LOOP_AUDIT" name "${args[@]}")
    if (( i == 0 )); then
        invoke 0 check
        invoke 0 build --release --native-proofs ${flags[@]+"${flags[@]}"}
        release=$pkg/target/release/ledger-check
        invoke 0 verify "$release.ofuda" "$release" ${flags[@]+"${flags[@]}"}
        cp "$release" "$work/control"
        cp "$release.ofuda" "$work/control.ofuda"
        invoke 0 build --release --locked ${flags[@]+"${flags[@]}"}
        cmp "$release" "$work/control"
        cmp "$release.ofuda" "$work/control.ofuda"
        echo 'control: every assertion after the loop was proved; native release built and verified'
    else
        invoke 1 check
        "$LOOP_AUDIT" refused "$work/messages" "$codes" "$pkg/src/main.mkt" "$i"
        if (( i == 7 )); then claim='assert a[0] == 7'; else claim='assert k == 7'; fi
        printf '%s: \140%s\140 after the loop was refused as open\n' "$label" "$claim"
    fi
done
echo 'The control was accepted and all 7 false variants were refused at the false assertion.'
