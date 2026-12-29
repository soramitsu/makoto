#!/bin/sh
# Check the replay planner independently of any archived Windows release.
set -eu
export LC_ALL=C
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
if [ -z "${S1_SERVICE_DRIVER:-}" ]; then
    "$here/build.sh" "$tmp"
    S1_SERVICE_DRIVER=$tmp/target/debug/s1_service
fi
case $S1_SERVICE_DRIVER in
    /*) ;;
    *) S1_SERVICE_DRIVER=$PWD/$S1_SERVICE_DRIVER;;
esac
export S1_SERVICE_DRIVER
driver=$S1_SERVICE_DRIVER
cd "$here/.."
digest() { shasum -a 256 "$1" | cut -d ' ' -f 1; }
reject() {
    if "$@" > "$tmp/out" 2>&1; then
        echo "Unexpected acceptance of $*" >&2
        exit 1
    fi
    grep -q 'invalid S1 service inputs' "$tmp/out"
}

# The first two digests cover the original source closure (sorted by
# role and module) and theorem audit. The third fixes the ordered parent
# and release probe requests checked against the original drivers.
while read -r name closure audit requests; do
    "$driver" plan "$name" > "$tmp/plan"
    cut -d ' ' -f 1,2 "$tmp/plan" | sort > "$tmp/roles"
    [ "$(digest "$tmp/roles")" = "$closure" ]
    "$driver" audit "$name" > "$tmp/audit"
    [ "$(digest "$tmp/audit")" = "$audit" ]
    "$driver" requests "$name" > "$tmp/requests"
    [ "$(digest "$tmp/requests")" = "$requests" ]
done < "$here/goldens.txt"
reject "$driver" plan unknown
mkdir -p "$tmp/bad/service"
for edit in 'del(.echo_lock.probes)' '.echo_lock.probes = []' \
            'del(.echo_lock.probes[1])' '.echo_lock.probes[0].package = "gate"' \
            '.echo_lock.probes[0].module = "EchoSharedProbe"' '.echo_lock.parents = ["host"]'; do
    jq "$edit" "$here/plans.json" > "$tmp/bad/service/plans.json"
    (cd "$tmp/bad" && reject "$driver" requests echo_lock)
done
echo 'Matched all 19 service dependency sets, input requests and Lean theorem audits.'

# Synthetic inputs exercise identity checks only. They supply no proof.
printf '{}' > "$tmp/echo.json"
core=$({ printf 'makoto.core.v1\000'; cat "$tmp/echo.json"; } | shasum -a 256 | cut -d ' ' -f 1)
cat > "$tmp/echo.ukehi" <<EOF
{"core":"sha256:$core","definitions":"D","prelude":"P","rules":2,
 "goals":[{"id":"a","class":"bounds","goal":"first"},{"id":"b","class":"bounds","goal":"second"}]}
EOF
cat > "$tmp/echo.ofuda" <<EOF
{"package":{"name":"echo","kind":"bin"},"codegen":{"target":"x86_64-pc-windows-msvc"},
 "core":"sha256:$core","definitions":"D","assumptions":[],
 "toolchain":{"prelude":"P","ukehi_rules":2},
 "obligations":[{"id":"a","class":"bounds","goal":"first"},{"id":"b","class":"bounds","goal":"second"}]}
EOF
set -- "$driver" release echo_lock echo "$tmp/echo.json" "$tmp/echo.ukehi"
"$@" "$tmp/echo.ofuda"
for edit in 's/"D"/"X"/' 's/"P"/"X"/' 's/"assumptions":\[\]/"assumptions":[1]/' \
            's/"ukehi_rules":2/"ukehi_rules":1/' 's/"second"/"other"/' \
            's/"name":"echo"/"name":"echo","name":"echo"/' 's/"a"/"b"/'; do
    sed "$edit" "$tmp/echo.ofuda" > "$tmp/changed"
    reject "$@" "$tmp/changed"
done
printf 'changed' > "$tmp/bad-core"
reject "$driver" release echo_lock echo "$tmp/bad-core" "$tmp/echo.ukehi" "$tmp/echo.ofuda"
printf 'echo: 4 unlock replays and 8 budget refusals OK\n' > "$tmp/probe"
"$driver" probe echo_lock EchoLockReplayProbe "$tmp/probe" > "$tmp/accepted"
cmp "$tmp/probe" "$tmp/accepted"
echo extra >> "$tmp/probe"
reject "$driver" probe echo_lock EchoLockReplayProbe "$tmp/probe"
first='echo: 43 intervening sites and 9 footprint controls OK'
second='echo: 12 shared allocation paths, 3 repeated launches and 30 controls OK'
printf '%s\n%s\n' "$first" "$second" > "$tmp/expected"
for fmt in '%s\r\n%s\r\n' '%s\r%s\r' '%s\n%s'; do
    printf "$fmt" "$first" "$second" > "$tmp/probe"
    "$driver" probe echo_shared EchoSharedProbe "$tmp/probe" > "$tmp/accepted"
    cmp "$tmp/expected" "$tmp/accepted"
done
printf '\r\n\r\n' >> "$tmp/probe"
reject "$driver" probe echo_shared EchoSharedProbe "$tmp/probe"

# The launcher must stop before invoking Lean if its parent objects are absent.
(cd "$tmp" && zip -q echo.zip echo.ofuda)
if sh ./service.sh echo_lock --work "$tmp/work" --inputs "$tmp" --reviewed "$tmp" \
    --checked "$tmp/absent" > "$tmp/log" 2>&1; then
    echo 'Missing checked proof sources accepted' >&2
    exit 1
fi
grep -q 'missing parent source ' "$tmp/log"
echo 'Checked release identity, probe output and parent refusal controls.'

# Each release is individually valid. A different toolchain build still
# invalidates the multi-service comparison before any parent is consulted.
for pkg in gate crypto; do
    cp "$tmp/echo.json" "$tmp/$pkg.json"
    cp "$tmp/echo.ukehi" "$tmp/$pkg.ukehi"
    sed -e "s/\"echo\"/\"$pkg\"/" -e "s/\"ukehi_rules\":2/\"ukehi_rules\":2,\"build\":\"$pkg\"/" \
        "$tmp/echo.ofuda" > "$tmp/$pkg.ofuda"
    (cd "$tmp" && zip -q "$pkg.zip" "$pkg.ofuda")
done
if sh ./service.sh host_conditions --work "$tmp/mixed" --inputs "$tmp" --reviewed "$tmp" \
    --provider "$tmp" --entry "$tmp/absent" --host "$tmp/absent" > "$tmp/log" 2>&1; then
    echo 'Mixed Windows builds accepted' >&2
    exit 1
fi
grep -q 'mixed Windows targets or toolchains' "$tmp/log"
echo 'Rejected mismatched Gate and Crypto builds.'

. "$here/check-fixtures.sh"
. "$here/check-corpus.sh"
sh "$here/check-package.sh"
