#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
if [[ $# != 1 ]]; then echo "usage: $0 DIR" >&2; exit 2; fi
work=$(mktemp -d "${TMPDIR:-/tmp}/demo-projection-test.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
cp "$1/"{core.json,process.c,traces.json} "$work/"
if [[ -z ${DEMO_PROJECTION:-} ]]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    export DEMO_PROJECTION="$work/target/debug/demo_projection"
fi
run() { bash "$here/check.sh" --history "$work" "$@"; }
run --traces > "$work/traces"
for module in DemoExecution DemoTable; do
    run --module "$module" > "$work/$module"
done
(cd "$work" && shasum -a 256 -c - <<'SHA'
64e383137775306c50e4c162f548bd98e624c061b6beb9a770b21749fe1ae06f  traces
ab9a6533a8d1ae15155888641813106181313cae259dbca5844c99b78d11a680  DemoExecution
a36080d703ddeab82841a05802cc5051c7d3652ace2b80fef92925ed7f7bbbea  DemoTable
SHA
)
reject() {
    local reason=$1 rc=0
    shift
    "$DEMO_PROJECTION" "$@" > "$work/output" 2> "$work/error" || rc=$?
    test "$rc" = 1
    test ! -s "$work/output"
    grep -Fxq "$reason" "$work/error"
}
inputs=("$work/core.json" "$work/process.c" "$work/traces.json")
sed 's/@display@/@display@@display@/' "$here/../DemoExecution.lean.inc" > "$work/doubled"
reject 'missing or repeated display projection' DemoExecution "${inputs[@]}" "$here/comparison.json" "$work/doubled"
printf '\n' >> "$work/process.c"
reject 'review the changed demo operations against DemoTable' display "${inputs[@]}" "$here/comparison.json"
printf '\n' >> "$work/core.json"
reject 'unexpected Core allocation traces' traces "${inputs[@]}"
