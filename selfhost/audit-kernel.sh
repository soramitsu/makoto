#!/bin/sh
# Assemble the arithmetic proof clauses only in a fresh scratch directory.
# Pin both sources. Recover the unannotated bytes by stripping just the new
# clauses, independently of how they were inserted, before releasing output.
set -eu
kernel=${1:?expected the original kernel}
out=${2:?expected a new directory}
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
mkdir "$out"
cp "$kernel" "$out/original.mkt"
sha256() {
    if command -v sha256sum >/dev/null 2>&1; then hash=$(sha256sum < "$1")
    else hash=$(shasum -a 256 < "$1"); fi
    printf '%s\n' "${hash%% *}"
}
[ "$(sha256 "$out/original.mkt")" = eca2020b5c5cb5fcf299c909f361cdd05fe9f228cd6ba224b302d65f7226ce93 ] ||
    { echo "Kernel source changed. Review the arithmetic overlay before use." >&2; exit 1; }

# Apply the pinned overlay at its exact original line numbers. Only the two
# function opening braces move, with all other old lines retained verbatim.
awk '
NR==FNR { line[NR]=$0; last=NR; next }
FNR<=2 { next }
/^@@ / {
    first = -int($2)
    if (first <= i || first > last) exit 1
    while (i+1 < first) print line[++i]
    next
}
/^[+]/ { print substr($0,2); next }
/^[ -]/ {
    if (++i > last || line[i] != substr($0,2)) exit 1
    if (substr($0,1,1) == " ") print line[i]
    next
}
{ exit 1 }
END { while (i < last) print line[++i] }
' "$out/original.mkt" "$here/maintainer/arithmetic/kernel.patch" > "$out/kernel.mkt"
[ "$(sha256 "$out/kernel.mkt")" = 127fab06799fb7fb888cfabca5c2803ed65b7a2c26f77b0184c72179c8281751 ] ||
    { echo "Unexpected annotated kernel source." >&2; exit 1; }

awk '
/^[[:space:]]*(requires|ensures|invariant|assert)[[:space:]]/ {next}
/^fn (add_at|add_product)\(.*\) -> bool$/ {pending=$0;next}
pending != "" && $0=="{" {print pending " {"; pending=""; next}
{print}
END {if (pending != "") exit 1}' "$out/kernel.mkt" > "$out/recovered.mkt"
cmp "$kernel" "$out/recovered.mkt"
echo 'Removing proof clauses restored the original kernel source.'
