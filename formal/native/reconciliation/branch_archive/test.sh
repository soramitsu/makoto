#!/bin/sh
# Exercise the operand proof profiles without the retail correspondence.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    bin=$tmp/branch_archive
    sh "$here/../../toolchain.sh" "${MAKOTO_DRIVER:?set MAKOTO_DRIVER to the self-hosted package driver}" "$here" "$bin"
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$tmp"
fixture=$here/fixtures
reports=$here/../operand_checks/fixtures
rejected=0
reject() {
    reason=$1
    shift
    rc=0
    "$bin" "$@" >out 2>err || rc=$?
    test "$rc" = 1
    test ! -s out
    test "$(cat err)" = "$reason"
    rejected=$((rejected + 1))
}
verify() { test "$(shasum -a 256 "$1" | cut -c1-64)" = "$2"; }

"$bin" options --controls >out
test "$(cat out)" = '{"controls":true}'
set -- options --bundle a --out b --lean-bin c
"$bin" "$@" --extension d --arbitrary --jobs 20 >selected
test "$(cat selected)" = '{"arbitrary":true,"bundle":"a","extension":"d","halt":true,"jobs":"20","lean-bin":"c","out":"b","prefixes":true}'
"$bin" "$@" --sail=d --snapshot e --prefixes >out
test "$(cat out)" = '{"bundle":"a","halt":true,"lean-bin":"c","out":"b","prefixes":true,"sail":"d","snapshot":"e"}'
"$bin" notice out >message
grep -q '116 sites, 111 requests and 196 paths' message
reject '' options --controls --jobs 1
reject '' options --controls --controls
reject '' options --controls=1
reject '' "$@" --extension=
reject '' "$@" --extension --arbitrary
reject '' "$@" --extension ''
reject '' "$@" --extension x --out=y
reject '' "$@" --extension x --unknown
reject '' "$@" --extension "$(printf '%4097s' x)"
reject '' "$@" --extension x "$(printf '%4097s' x)"
reject '' "$@" --extension "$(printf '\377')"
reject '' options --bundle a --out b --extension c
reject 'use --extension or both --sail and --snapshot' "$@" --extension d --snapshot e
reject 'use --extension or both --sail and --snapshot' "$@" --extension d --sail e
reject 'use --extension or both --sail and --snapshot' "$@" --sail d
reject 'separate caches require --trusted-objects' "$@" --extension d --branch-objects e
reject 'separate caches require --trusted-objects' "$@" --extension d --memory-objects e
reject 'expected --jobs in 1..20' "$@" --extension d --jobs 0
reject 'expected --jobs in 1..20' "$@" --extension d --jobs 21
reject 'requires Lean 4.30.0' version 'Lean (version 4.30.1, fixture)'
test "$("$bin" version 'Lean (version 4.30.0, fixture)')" = ok

mkdir local staged split
for suffix in '' Bound Run; do echo 'import Std' >"local/BranchOperands$suffix.lean"; done
"$bin" source local "$fixture/generated.json" >modules
verify modules 5d0ce920ceb05a3b05fa4eb528d9fecf186238ed48e2e1c4dc8648a918c20610
reject 'different operand extension' extension local modules
reject 'different operand extension' modules local selected modules
reject 'different instruction observations' observations modules
reject '' source local modules
rm local/BranchOperands.lean
reject '' source local "$fixture/generated.json"
"$bin" metadata "$fixture/metadata.json" >inputs
verify inputs 038b3371e13d7a54c1af2fc6a149562e1dab91990ef959420590a06bafe56f38
sed 's/116/117/' "$fixture/metadata.json" >bad
reject '' metadata bad
sed 's/"gcs_queries":20/"gcs_queries":19/' "$fixture/metadata.json" >bad
reject '' metadata bad

# Only MemoryCallsControls should remain outside the operand graph.
{
    printf '["BranchOperandsControls"'
    i=0
    while [ "$i" -lt 830 ]; do
        printf ',"Prior%s"' "$i"
        i=$((i + 1))
    done
    printf ']\n'
} >reach
sed 's/]$/,"MemoryCallsControls"]/' reach >all
test "$("$bin" closure all reach)" = ok
reject 'wrong operand closure' closure all all
reject 'wrong operand closure' closure reach reach
sed 's/Prior829/Unknown/' reach >bad
reject 'wrong operand closure' closure all bad

echo '[]' >extra
"$bin" stage staged modules extra >order
verify order 053075497520f6b341213550c4324676ca1789b87ddd2aecebd417987da35cb2
reject '' stage staged modules extra
echo '["Unknown"]' >bad
reject 'incorrect warm replay order' stage staged modules bad
reject '' logs staged modules order
while IFS= read -r name; do cp "staged/$name.lean" "staged/$name.log"; done <order
"$bin" logs staged modules order >collected
test "$(jq -cS . collected)" = "$(cat modules)"
reject 'changed operand replay' verify "$reports/reports.json"
reject 'missing operand reports' verify "$reports/general.json"
"$bin" probes modules "$reports/reports.json" >edits
verify edits 8f7902fbd3e0828e8eef256dbb51a477b13347391e7bcfbfbc331281579ff5fb
reject '' probes modules "$reports/general.json"
reject 'missing operand reports' split split selected modules "$reports/reports.json"
echo '{}' >base
reject 'changed operand replay' split split base modules "$reports/reports.json"
test -z "$(ls -A split)"
echo "Checked operand profiles, warm replay order and ten evidence edits. Rejected $rejected invalid inputs."
