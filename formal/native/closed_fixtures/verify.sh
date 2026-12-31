#!/bin/bash
# Prove two closed fixtures of the committed library with core_closed.sh
# and compare the receipts with those of the Python driver it replaces.
# Lean also has to refuse the claim about a changed fixture that the
# observer still executes. Lean 4.30 has to be on the path.
set -euo pipefail
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)
native=$(cd "$here/.." && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/closed-verify.XXXXXXXX")
finished=
trap 'rm -rf "$work"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
work=$(cd "$work" && pwd -P)
# shellcheck source=formal/native/release/literal_tools.sh
. "$native/release/literal_tools.sh"
# shellcheck source=formal/native/closed_fixtures/tools.sh
. "$native/closed_fixtures/tools.sh"
MAKOTO_LITERAL_MACHINE=${MAKOTO_LITERAL_MACHINE:-$(literal_build release/literal_machine)}
export MAKOTO_LITERAL_MACHINE
gzip -dc "$here/fixture/library.gz" >"$work/library"
gzip -dc "$here/fixture/core.json.gz" >"$work/signatures"
closed_start "$work/library" "$work/signatures"
export MAKOTO_IMAGE_READER=$reader MAKOTO_CLOSED_FIXTURES=$fixtures
fail() { echo "$1" >&2; exit 1; }

echo '["simdutf8::invalid_span_and_empty_span","payload::scalar_payloads"]' >"$work/chosen"
jq -c '[.fns[]|select(.intrinsic == null)|.name|.module+"::"+.name]' "$work/core" >"$work/callees"
literals() {
    bash "$native/core_closed.sh" literals "$work/library" "$work/signatures" \
        "$work/chosen" "$work/callees" "$work/proved" "$1"
}
literals "$work/record"
jq -c '.closed[]' "$work/record" | diff "$here/fixture/receipts" - || fail 'a receipt differs from the recorded one'

# The fixture ends with a comparison of the canary. Another slot leaves
# the paths alone and makes its claim false.
echo '["payload::scalar_payloads"]' >"$work/one"
id=$(closed_id payload scalar_payloads)
place=$(jq --argjson id "$id" '.[]|select(.[0]==$id)|.[2]+28' "$work/given/ranges")
[ "$(od -An -v -t x4 -j "$place" -N 4 "$work/library" | tr -d ' ')" = f81e83a8 ] || fail 'missing canary store'
mkdir "$work/edited"
cp "$work/library" "$work/edited/image"
printf '\003' | dd of="$work/edited/image" bs=1 seek="$((place+1))" conv=notrunc 2>/dev/null
closed_open "$work/edited"
status=0
closed_units "$work/edited" "$work/refused" plain "$work/callees" "$work/one" >"$work/reason" 2>&1 || status=$?
if [ "$status" != 4 ] || ! grep -q error "$work/reason"; then
    cat "$work/reason" >&2
    fail 'accepted a moved canary'
fi
echo 'Matched two proved fixtures and one refused claim.'
finished=yes
