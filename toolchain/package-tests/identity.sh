# The certificate names the sources that the toolchain carries: the standard
# library and the contracts of the operations of the host. SOURCES is the tree
# that the tool was built from, by default this repository. The transcript has
# no digest, since each tree has its own.
. "$here/lib.sh"
sources=${SOURCES:-$root}
language=0.2.0 profile=makoto-linear/4
package carried carried -
file carried/src/main.mkt 'fn main() {}'
json --package carried build --release --unreviewed --native-proofs
brief
flat "$(released carried)/carried.ofuda" > certificate
# A list of names with digests, in the canonical form of JSON.
listed() { awk '{ printf "%s[\"%s\",\"%s\"]", (NR == 1 ? "[" : ","), $1, $2 } END { printf "]" }'; }
for file in "$sources"/std/*.mkt "$sources"/std/text/src/*.mkt "$sources"/std/collections/src/*.mkt "$sources"/std/uint/src/*.mkt "$sources"/std/bigint/src/*.mkt; do
    [ ! -f "$file" ] || [ -L "$file" ] || echo "${file##*/} $file"
done | LC_ALL=C sort | while read -r name path; do echo "std/$name $(sha < "$path")"; done | listed > std
same() { # MEMBER DIGEST WHAT
    if grep -q -x -F ".toolchain.$1 \"sha256:$2\"" certificate; then note "$1 is the digest of $3"
    else note "MISMATCH: $1 is not the digest of $3"; fi
}
same std "$(digest_of source-tree std)" 'the files of std'
same intrinsic_contracts "$(digest_of source "$sources/std/intrinsics.spec.mkt")" std/intrinsics.spec.mkt
# The checker of this profile uses none of the modules in Lean. The parts
# named example have releases that do.
printf '[]' > none
same proof_library "$(digest_of proof-library none)" 'an empty library'
