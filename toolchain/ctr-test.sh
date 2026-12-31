#!/bin/sh
# Check the unchanged ctr library under its frozen source lock. The pin
# commits to all 26 generated safety statements, including the goal order.
set -eu
derive=$1
package=$2
library=$3
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-ctr-proof.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
printf 'makoto-seed/1 sha256:d106db939caa644115f6c26fe78b0c049fce8337eff7d0aad0da709d86688a53\n' > "$tmp/lock"
"$package" locked "$library" "$tmp/lock" > "$tmp/input"
"$derive" qualified "$tmp/input" "$here/ctr.qualification"

# Shifting an unrestricted byte by 25 can overflow a u32. The second
# rejection uses the changed input and its actual regenerated statements.
sed 's/<< 24/<< 25/' "$tmp/input" > "$tmp/changed"
cat > "$tmp/rebound" <<'PIN'
makoto-qualified-statements/1
input 179dd69bcfc737dd9456de2361cc7288c33e0edc1fc0ea5d2aeb8605c99398cc
statements 24ee561b6cc9ab69139322496c411349c518053138a0ac773842c8139c061fe9
count 26
PIN
for pin in "$here/ctr.qualification" "$tmp/rebound"; do
    status=0
    "$derive" qualified "$tmp/changed" "$pin" > "$tmp/out" 2> "$tmp/log" || status=$?
    if [ "$status" != 1 ] || [ -s "$tmp/out" ]; then
        echo 'Expected refusal for the changed shift.' >&2
        exit 1
    fi
done
echo 'CTR safety statements and two changed-shift refusals passed.'
