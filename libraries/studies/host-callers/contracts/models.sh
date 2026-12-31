#!/bin/sh
# Print the checked algorithm behind every pinned contract model for review.
#   models.sh EXPORTS NEW_DIRECTORY
# EXPORTS holds iroha, iroha_config and iroha_p2p as export.py wrote them. The
# Makoto front end checks each package before its Core program is read.
# NEW_DIRECTORY receives the canonical graphs as graphs/DIGEST.json and the
# rows of each package. The union of the rows has to be models.tsv. This never
# writes a source declaration or a pin. TOOLS may name a directory that
# ../../core.sh has filled and BIN the toolchain directory.
set -eu
export LC_ALL=C
[ "$#" = 2 ] || { echo "usage: models.sh EXPORTS NEW_DIRECTORY" >&2; exit 2; }
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd "$here/../../../.." && pwd -P)
exports=$(CDPATH='' cd "$1" && pwd -P)
mkdir "$2"
work=$(CDPATH='' cd "$2" && pwd -P)
mkdir "$work/graphs"
tools=${TOOLS:-}
if [ -z "$tools" ]; then
    tools=$work/tools
    sh "$here/../../core.sh" "$tools" makotoc identity
fi
cut -f1 "$here/models.tsv" > "$work/names"
for name in iroha iroha_config iroha_p2p; do
    "$tools/makotoc" emit-core --std "$root/std" "$exports/$name/$name" > "$work/$name.json"
    "$tools/identity" review "$work/$name.json" "$work/graphs" < "$work/names" > "$work/$name.tsv"
done
sort -u "$work/iroha.tsv" "$work/iroha_config.tsv" "$work/iroha_p2p.tsv" > "$work/rows"
diff -u "$here/models.tsv" "$work/rows"
echo "$(wc -l < "$work/rows" | tr -d ' ') contract models match models.tsv"
