#!/bin/sh
# Run every checked example in the exported package. A count mismatch
# catches both skipped predicates and a change to the pinned inputs.
set -eu
seed=$1
package=$2
checked=$3
catalog=$4
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-ciborium.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
printf '%s\n' 'makoto-seed/1 sha256:6cdedb482cd8866680ce31a557cd024ff41f4e4f6bb42254550698fe81dbe1be' > "$tmp/lock"
"$package" locked "$catalog/ciborium" "$tmp/lock" > "$tmp/input"
test "$(grep -c '^example ' "$tmp/input")" -eq 41
for tool in "$seed" "$checked"; do
    "$tool" < "$tmp/input" > "$tmp/test.c"
    if [ "$tool" = "$checked" ]; then
        test "$(grep -c '^m_bool admitted=1;' "$tmp/test.c")" -eq 41
    fi
    "${CC:-cc}" -O2 -std=c11 -DMAKOTO_TEST -Werror=return-type "$tmp/test.c" -o "$tmp/test"
    "$tmp/test" </dev/null
done
echo 'Ciborium built in both modes and passed all 41 checked examples.'
