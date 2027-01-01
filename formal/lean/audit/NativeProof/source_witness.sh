#!/usr/bin/env bash
# Independently prove each released lower bound from its original
# proposition, packaged weights and actual interpreter response.
set -euo pipefail
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
formal=$(CDPATH='' cd "$here/../.." && pwd -P)
root=$(CDPATH='' cd "$formal/../.." && pwd -P)
usage() {
    echo 'Usage: source_witness.sh [--kamotsu PATH] [--runner PATH] [--lean-path PATH]'
}
cli=${KAMOTSU:-$root/target/debug/kamotsu}
runner=
modules=$formal/.lake/build/lib/lean
while [[ $# -gt 0 ]]; do
    case "$1" in
        --kamotsu) cli=$2; shift 2 ;;
        --runner) runner=$2; shift 2 ;;
        --lean-path) modules=$2; shift 2 ;;
        -h|--help) usage; exit 0 ;;
        *) usage >&2; exit 2 ;;
    esac
done
case $cli in /*) ;; */*) cli=$PWD/$cli ;; esac
case $modules in /*) ;; *) modules=$PWD/$modules ;; esac
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-proof-audit.XXXXXXXX")
work=$(CDPATH='' cd "$work" && pwd -P)
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
source "$here/core_decoder/build.sh"
if [[ -z ${KERNEL_MODEL:-} ]]; then
    build_kernel_tool kernel_model
    KERNEL_MODEL=$work/kernel_model/target/debug/kernel_model
fi
if [[ -z ${KERNEL_CASES:-} ]]; then
    build_kernel_tool kernel_cases
    KERNEL_CASES=$work/kernel_cases/target/debug/kernel_cases
fi
if [[ -z ${SOURCE_CASE:-} ]]; then
    build_kernel_tool source_case
    SOURCE_CASE=$work/source_case/target/debug/source_case
fi
select_runner
lean=$(cd "$formal" && lake env which lean)
checker=$(cd "$formal" && lake env which leanchecker)
goal='balance::lower#d.lemma.1'
help=$("$cli" --help 2>&1)
flag=
if [[ $help =~ (^|[[:space:]])--unreviewed([[:space:]]|$) ]]; then flag=--unreviewed; fi
package() {
    local destination=$1 conclusion=$2 fixture=$here/source_case/fixture
    mkdir -p "$destination/src"
    cp "$fixture/Kamotsu.toml.in" "$destination/Kamotsu.toml"
    echo 'fn noop() {}' > "$destination/src/balance.mkt"
    sed "s/@0@/$coefficient/;s/@1@/$conclusion/" "$fixture/balance.proof.mkt.in" \
        > "$destination/src/balance.proof.mkt"
}
for coefficient in 2 1099511627776; do
    dir=$work/$coefficient
    good=$dir/good
    bad=$dir/bad
    release=$good/target/release/witness
    package "$good" 'x >= 0'
    package "$bad" 'x > 0'
    (
        cd "$good" &&
        "$cli" build --release $flag --native-proofs &&
        "$cli" verify $flag "$release.ofuda" "$release"
    ) > "$dir/release.log" 2>&1 || { cat "$dir/release.log" >&2; exit 1; }
    (cd "$good" && "$cli" explain "$goal") > "$dir/explain" 2>&1
    "$SOURCE_CASE" matrix "$dir" "$coefficient" "$release.ofuda" "$release.evidence" > "$dir/matrix"
    "$runner" --core > "$dir/frame"
    "$KERNEL_MODEL" pinned "$dir/frame" "$root/toolchain/nativeproof/np_audited.mkt" \
        "$here/source_case/Header.lean.in" "$dir"
    "$KERNEL_CASES" matrix "$dir/matrix" > "$dir/inputs"
    head -n 1 "$dir/inputs" > "$dir/call"
    "$runner" < "$dir/call" > "$dir/report"
    "$SOURCE_CASE" proof "$dir" "$here/kernel_cases/Kernel.lean.in" \
        "$here/source_case/Concrete.lean.in" > "$dir/Concrete.lean"
    (
        cd "$dir"
        export LEAN_PATH="$dir:$modules:$formal/.lake/build/lib/lean"
        "$lean" -j2 -DwarningAsError=true -o Concrete.olean Concrete.lean
        "$checker" Concrete
    )
    if (cd "$bad" && "$cli" build --release $flag --native-proofs) > "$dir/refusal" 2>&1; then
        echo 'Unexpected release of the strict inequality' >&2
        exit 1
    fi
    grep -Fq "$goal" "$dir/refusal"
    [[ ! -e $bad/target/release/witness.ofuda ]] || exit 1
    echo "Independent kernel accepted $goal with weights $(cat "$dir/weights") and rejected the strict mutation."
done
