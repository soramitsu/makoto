#!/bin/sh
# One public signature and N-1 module-private functions fill the table.
# Reference the last function to exercise both lookup and insertion.
set -eu
derive=$1
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-catalog.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
frame() {
    {
        printf 'mod z;\nfn main() {}\n\n#file z\n'
        awk -v n="$1" 'BEGIN { for(i=1;i<n;i++) printf "fn entry%d(x: usize) -> usize { x }\n",i; printf "pub fn check_last(x: usize) { let y = entry%d(x); assert y == y; }\n",n-1 }'
        printf '\n#spec z\npub fn check_last(x: usize);\n'
    } > "$tmp/input"
}
frame 2
"$derive" inventory "$tmp/input" > "$tmp/reference"
[ -s "$tmp/reference" ]
# Keep both earlier boundaries and check the final pair in body_record.
for size in 1024 1025 2048 2049 4095 4096; do
    frame "$size"
    "$derive" inventory "$tmp/input" > "$tmp/full"
    cmp "$tmp/reference" "$tmp/full"
done
frame 4097
rc=0
"$derive" inventory "$tmp/input" > "$tmp/over" 2> "$tmp/log" || rc=$?
[ "$rc" = 1 ] && [ ! -s "$tmp/over" ] || exit 1
echo 'The verifier resolved 4,096 visible declarations and refused the next before publishing statements.'
