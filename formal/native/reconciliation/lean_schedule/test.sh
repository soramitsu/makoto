#!/bin/sh
# Independent dependency, readiness and report checks for the batch proofs.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if test "$#" = 0; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    bin="$work/target/debug/lean_schedule"
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$work"
deny() {
    reason=$1
    shift
    if "$bin" "$@" >out 2>diagnostic || test -s out; then
        echo "accepted invalid input $*" >&2
        exit 1
    fi
    if [ -n "$reason" ]; then grep -Fq "$reason" diagnostic; fi
}
select_jobs() {
    printf '%b' "$1" >status
    "$bin" select plan status >observed
    printf '%s\n' "$2" | cmp - observed
}

# The leaves become available in submission order after Start finishes.
printf 'End\nB\nA\nStart\n' >names
printf 'import A\nimport B\n' >End.lean
printf 'import Start\n' >B.lean
printf '  import\tStart -- direct dependency\r\n' >A.lean
printf 'import Std\n' >Start.lean
"$bin" graph names End.lean B.lean A.lean Start.lean >plan
printf '4\n2 0\n1 0\n3 1\n3 2\n' | cmp - plan
select_jobs '\000\000\000\000' '[3]'
# Failure of Start never marks it done. No dependent may be submitted.
select_jobs '\000\000\000\001' '[]'
select_jobs '\000\000\000\002' '[1,2]'
select_jobs '\000\001\002\002' '[]'
select_jobs '\000\002\002\002' '[0]'
select_jobs '\002\002\002\002' '[]'
printf '\001\000\000\002' >status
deny '' select plan status
printf '5\n' >plan
select_jobs '\000\000\000\000\000' '[0,1,2]'
select_jobs '\001\001\000\000\000' '[2]'
printf '\001\001\001\001\000' >status
deny '' select plan status
: >empty
deny empty graph empty
printf 'A\nA\n' >bad
deny duplicate graph bad A.lean A.lean
printf 'A\n' >bad
deny 'missing Lean import in A' graph bad A.lean
printf 'import B C\n' >changed
deny 'unexpected import in A' graph bad changed
printf 'A\nB\n' >bad
printf 'import B\n' >first
printf 'import A\n' >second
"$bin" graph bad first second >plan
printf '\000\000' >status
deny 'cyclic Lean imports' select plan status
printf '["Lean","Lean"]' >versions
"$bin" versions versions | grep -qx ok
printf '["Lean","other"]' >versions
deny 'different Lean versions' versions versions

printf '{"A.lean":"abc"}' >old
printf '{"A.lean":"abc","B.lean":"def"}' >new
printf 'A\nB\nA\nBridge\n' >names
"$bin" join old new names >joined
printf 'A\nB\nBridge\n' | cmp - joined
deny 'common modules differ' join new old names
printf '{"A.lean":"def"}' >edited
deny 'common modules differ' join old edited names
printf '0x30' >start
printf '0x34' >shifted
printf 'def guard := @GUARD@\n' >template
printf true >guard
printf 'def guard := true\n' >wrapper
printf 'import Wrapper\n' >timed
"$bin" driver start start template guard timed wrapper timed | grep -qx ok
deny disconnected driver start shifted template guard timed wrapper timed
deny 'driver expressions differ' driver start start template guard timed template timed
deny 'driver expressions differ' driver start start template guard timed wrapper empty
echo 'Checked the diamond schedule, worker limit, invalid graphs, versions, shared files and drivers.'
