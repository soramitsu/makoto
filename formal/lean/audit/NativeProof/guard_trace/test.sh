#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/guard-trace.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [[ -z ${GUARD_TRACE:-} ]]; then
    cp -R "$here/"{Kamotsu.toml,src} "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    GUARD_TRACE=$work/target/debug/guard_trace
fi

cat >"$work/trace" <<'EOF'
B 1 1 8
L 1 1 2 16 24 0
G 1 1 1 0
T 1 1 1
F 1 2 0
G 1 2 11 0
E 1 2 8
EOF
"$GUARD_TRACE" split "$work/trace" >"$work/marks"
"$GUARD_TRACE" labels "$here/sites.tsv" >"$work/labels"
(
    cd "$work"
    shasum -a 256 -c <<'EOF'
29b0c4387f9e4e7517a5c750709794810e9e4dea24c76657d220701835ae8e64  marks
f4c9cd8719d9ea9fff85bf3bd4b644f3702daf68ffc5d1d367f76fdcad4f9e46  labels
EOF
)
reject() {
    local rc=0 reason=$1
    shift
    "$GUARD_TRACE" "$@" >"$work/out" 2>"$work/err" || rc=$?
    test "$rc" -eq 1
    test ! -s "$work/out"
    grep -Fqx "$reason" "$work/err"
}
reject 'wrong combined observation count' interleave "$work/trace"
reject 'missing guard observer' program "$here/sites.tsv" "$work/trace"
printf 'local_guard(1, !!(insert))\n' >"$work/bad"
reject 'duplicate guard observer' caller "$here/sites.tsv" "$work/bad"
for event in 'G 1 1 1 2' 'G 1 1 01 0' 'G 1 1 12 0' 'G 2 1 1 0' 'G 1 1 1 0 0'; do
    printf 'B 1 1 8\n%s\n' "$event" >"$work/bad"
    reject 'malformed guard observation' split "$work/bad"
done
echo 'Matched the 11 guard labels and marker counts. Rejected eight malformed inputs.'
