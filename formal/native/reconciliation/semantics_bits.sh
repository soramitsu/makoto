#!/bin/sh
# Check the calls of the 64-bit primitives, where result descriptors go and
# the optional single-bit repair of the runtime.
#
# The functions options and readers assign variables by name.
# One step of semantics_archive.sh runs in a subshell with its own $work.
# shellcheck disable=SC2154,SC2031
set -eu
# Bash keeps set -e inside $( ) only in this mode.
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
usage() {
    echo 'usage: semantics_bits.sh --packet DIR --arm DIR --ir DIR --flow DIR'
    echo '       (--archive DIR | --out DIR --build DIR --gmp DIR --lean-bin DIR)'
}
# shellcheck source=integrated_host.sh
. "$here/integrated_host.sh"
# shellcheck source=semantics_host.sh
. "$here/semantics_host.sh"
guard
# shellcheck source=semantics_archive.sh
. "$here/semantics_archive.sh"
options 'packet arm ir flow' 'build gmp lean-bin out archive' '' "$@"
one_of out archive
lean=$lean_bin
[ -n "$out" ] || paired
readers semantics_extract bit_repair gzip_member

pinned "$flow/report.json" 1048576 "$(report_pin flow)" >/dev/null || exit 1
if [ -n "$out" ]; then
    [ -n "$build" ] && [ -n "$gmp" ] && [ -n "$lean" ] || proof_die 'need --build, --gmp and --lean-bin'
    joint "$packet" "$arm" "$build"
else joint "$packet" "$arm"
fi

# The listings of the qualified object.
pinned "$ir/report.json" 1048576 "$(report_pin ir)" >/dev/null || exit 1
mkdir "$work/ir"
jq -r '.modules | to_entries[] | "\(.key) \(.value)"' "$plan" >"$work/modules"
while read -r name want; do
    restored "$ir/$name.gz" "$work/ir/$name"
    [ "$(sha256 "$work/ir/$name")" = "$want" ] || proof_die "wrong IR $name"
done <"$work/modules"
ask "$semantics_extract" bits extracted "$work/ir" "$work/data/sites.json" >"$work/data/pointers.json"
rm -r "$work/ir"

ask "$bit_repair" repair "$work/joint/lib/sail.c" >"$work/repaired.c"
ask "$bit_repair" patch "$work/joint/lib/sail.c" >"$work/data/update.patch"
cp "$here/semantics_bits.c" "$work/data/trial.c"
proof_value "$plan" /bits/original >"$work/data/original.txt"
proof_value "$plan" /bits/candidate >"$work/data/candidate.txt"

# The first link checks all previous pins, with both integrated repairs.
if [ -n "$out" ]; then
    mkdir "$work/link"
    exe=$(joint_link policy "$gmp" "$here/semantics_bits.c" "$work/joint" "$work/link")
    (cd "$work/link" && "$exe") >"$work/native.txt" || proof_die 'original runtime behavior'
    cmp -s "$work/native.txt" "$work/data/original.txt" || proof_die 'original runtime behavior'
    cp "$work/repaired.c" "$work/link/sail.c"
    prefix=$(absolute "$gmp")
    exe=$(joint_link_trial "$work/link" "$prefix" candidate)
    (cd "$work/link" && "$exe") >"$work/native.txt" || proof_die 'repaired runtime behavior'
    cmp -s "$work/native.txt" "$work/data/candidate.txt" || proof_die 'repaired runtime behavior'
fi
sites=$(proof_archive count "$work/data/sites.json")
handlers=$(proof_archive count "$work/data/pointers.json" /forwarding/closure)
echo "$sites bit primitive calls $handlers result handlers"

names=$(jq -r '.bits.modules[]' "$plan")
for name in $names; do cp "$here/$name.lean" "$work/data/"; done
before=$(sha256 "$work/joint/lib/sail.c")
after=$(sha256 "$work/repaired.c")
jq --slurpfile policy "$policy" --arg before "$before" --arg after "$after" '{parent: .reports.flow, ir: .reports.ir,
        model: $policy[0].model, object: $policy[0].object, before: $before, after: $after}' "$plan" >"$work/stats.json"
proof_json "$plan" /bits/controls >"$work/controls.json"
imports=$(proof_value "$plan" /bits/imports)
sealed bits "$imports" "$work/controls.json" 1
finished=yes
