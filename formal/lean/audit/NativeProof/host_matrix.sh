#!/usr/bin/env bash
# Lift the call of the arithmetic checker, then run the production driver and
# six copies with one changed line on signed matrices. The expected calls
# come from the independent encoder in host_matrix/src/cases.mkt.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
root=$(cd "$here/../../../.." && pwd -P)
usage() { echo "usage: $0 [--write]"; }
write=0
for flag in "$@"; do
    case "$flag" in
        --write) write=1 ;;
        --help|-h) usage; exit 0 ;;
        *) usage >&2; exit 2 ;;
    esac
done
work=$(mktemp -d "${TMPDIR:-/tmp}/host-matrix.XXXXXXXX")
work=$(cd "$work" && pwd -P)
trap 'rm -r "$work"' EXIT
trap 'exit 1' INT TERM HUP
data="$here/host_matrix"
. "$here/host_call/tools.sh"
. "$here/production/tools.sh"
host_call_program
host_model matrix HostMatrixSource "$write"
if [[ -z ${HOST_MATRIX:-} ]]; then
    mkdir "$work/host_matrix"
    cp -R "$data"/{Kamotsu.toml,src} "$work/host_matrix/"
    "${KAMOTSU:-kamotsu}" --package "$work/host_matrix" build >&2
    HOST_MATRIX="$work/host_matrix/target/debug/host_matrix"
fi
# One program holds the driver and the changed copies, kernel_0 to kernel_6.
driver=$root/toolchain/nativeproof/np_kernel.mkt
host=$here/production/host
if [[ -z ${HOST_DRIVER:-} ]]; then
    cp "$driver" "$work/kernel_0.mkt"
    # A module has the name of its file.
    cp "$host/recorder.mkt" "$work/np_audited.mkt"
    copies=("np_audited=$work/np_audited" "kernel_0=$work/kernel_0")
    count=0
    {
        cat "$host/matrix.mkt.in"
        echo 'fn checked(which: u64, k: &mut Kernel, b: &Branches, chosen: &[u64]) -> u64 uses alloc, io {'
        while IFS=$'\t' read -r before after; do
            count=$((count+1))
            production_change "$driver" "$before" "$after" > "$work/kernel_$count.mkt"
            copies+=("kernel_$count=$work/kernel_$count")
            echo "    if which == $count { return kernel_$count::check(&mut k,&b,0,&chosen); }"
        done < "$data/changes.tsv"
        echo '    kernel_0::check(&mut k,&b,0,&chosen)'
        echo '}'
        [[ $count == 6 ]] || exit 1
    } > "$work/matrix.mkt"
    seed=$(production_seed)
    MAKOTO_SEED=$seed sh "$here/production/build.sh" "$work/matrix.mkt" "$work/driver" "${copies[@]}" >&2
    HOST_DRIVER=$work/driver
fi
"$HOST_MATRIX" input > "$work/input"
for index in 0 1 2 3 4 5 6; do
    "$HOST_DRIVER" "$work/input" "$index" > "$work/$index"
done
"$HOST_MATRIX" observed "$work/input" "$work" > "$work/summary"
# Rows of unequal length: the old driver refused them, a branch of the
# production driver has one width and cannot hold them.
echo '2/1;2,3/0,1' > "$work/ragged"
[[ $("$HOST_MATRIX" expected "$work/ragged") == reject ]] || exit 1
if "$HOST_DRIVER" "$work/ragged" 0 > "$work/out" 2> "$work/err"; then
    echo 'A branch held rows of unequal length' >&2
    exit 1
fi
[[ ! -s $work/out ]] || exit 1
grep -qx 'matrix: input without a form' "$work/err"
cat "$work/summary"
