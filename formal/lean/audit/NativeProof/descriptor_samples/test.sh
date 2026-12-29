#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
history=$(cd "$1" && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/descriptor-samples.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
for tool in descriptor_samples local_origins; do
    key=$(printf '%s' "$tool" | tr '[:lower:]' '[:upper:]')
    if [[ -z ${!key:-} ]]; then
        mkdir "$work/$tool"
        cp -R "$here/../$tool/"{Kamotsu.toml,src} "$work/$tool/"
        "${KAMOTSU:-kamotsu}" --package "$work/$tool" build >&2
        export "$key=$work/$tool/target/debug/$tool"
    fi
done
rows=$history/table_cases.json
owners=$history/payload_owners.json
"$LOCAL_ORIGINS" search "$rows" >"$work/selections"
"$DESCRIPTOR_SAMPLES" routes "$rows" "$owners" "$work/selections" >"$work/routes"
(
    cd "$work"
    shasum -a 256 -c <<'EOF'
9e070c08afcb87d54f83065a2c7c9f6674b52766a3132aa92709b9ba4237a1a9  routes
EOF
)
reject() {
    local rc=0
    "$DESCRIPTOR_SAMPLES" "$@" >"$work/out" 2>"$work/err" || rc=$?
    test "$rc" -eq 1
    test ! -s "$work/out"
}
printf '[]' >"$work/bad"
reject routes "$rows" "$owners" "$work/bad"
reject program "$work/bad"
grep -qx 'review changed local assignment' "$work/err"
reject harness "$work/bad"
grep -qx 'review local drop' "$work/err"
printf 'mk_drop_mk_vec_uint8_t(&old.value); mk_drop_mk_s5(&key);' >"$work/bad"
reject harness "$work/bad"
grep -qx 'review local controls' "$work/err"
echo 'Matched all 35 routes. Rejected missing selections and three incomplete C inputs.'
