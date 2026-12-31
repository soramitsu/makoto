#!/bin/sh
# Cross-check new Makoto witnesses against the production verifier.
# Only a disposable copy of the unreviewed local rehearsal is reassembled.
set -eu
export LC_ALL=C
pkg=${1:?expected a qualified package}
trace=${2:?expected a matching direct receipt JSONL export}
artifact=${3:-makoto_seed}
case $artifact in makoto_seed|seed_package) ;; *) echo 'expected makoto_seed or seed_package' >&2; exit 2;; esac
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
bin=${BIN:-$here/../target/toolchain}
tool=$(command -v "${KAMOTSU:-kamotsu}")
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-reproof.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
src=$tmp/src
mkdir "$src"
cp "$here/tests/reproof.mkt" "$src/main.mkt"
set -- records statement search branches witness bundle digest files
for module do
    cp "$here/tools/$module.mkt" "$src/"
    if [ -f "$here/tools/$module.spec.mkt" ]; then cp "$here/tools/$module.spec.mkt" "$src/"; fi
done
kernel=$here/../crates/kamotsu/src/native_proof/kernel.mkt
[ "$(tail -n 1 "$kernel")" = 'fn main() {}' ]
sed '$d' "$kernel" >> "$src/branches.mkt"
"$here/input.sh" "$src" "$@" > "$tmp/input"
"$bin/makoto-seed" < "$tmp/input" > "$tmp/reproof.c"
"${CC:-cc}" -std=c11 -O2 -Werror=return-type "$tmp/reproof.c" -o "$tmp/reproof"

released=$pkg/target/release/$artifact
pin=$(basename "$(readlink "$pkg/target/release")")
if command -v sha256sum >/dev/null 2>&1; then
    sha=$(sha256sum < "$trace")
else
    sha=$(shasum -a 256 < "$trace")
fi
"$bin/makoto-audit" "$released.ofuda" "$pin" "$released" "$released.evidence" "$trace" "${sha%% *}" "$pkg"
"$tmp/reproof" "$released.ofuda" "$trace" > "$tmp/records"
[ -s "$tmp/records" ]
candidate=$tmp/$artifact
cp "$released" "$candidate"
cp -R "$released.evidence" "$candidate.evidence"
count=0
changed=0
: > "$tmp/changes"
while IFS=' ' read -r old plain ordinary marked prepared; do
    case "$old$plain$marked" in *[!0-9a-f]*) exit 1;; esac
    [ "${#old}" = 64 ] && [ "${#plain}" = 64 ] && [ "${#marked}" = 64 ] || exit 1
    count=$((count + 1))
    [ -f "$candidate.evidence/$old" ] && [ ! -L "$candidate.evidence/$old" ] || exit 1
    # Only the selector is read after the independent proposal pass.
    # Both candidates were replayed before their bytes left Makoto.
    if grep -q '"prepared":true,' "$candidate.evidence/$old"; then
        new=$marked
        cert=$prepared
    else
        new=$plain
        cert=$ordinary
    fi
    if [ "$old" != "$new" ]; then
        changed=$((changed + 1))
        [ ! -e "$candidate.evidence/$new" ] || exit 1
        printf 's/"evidence":"sha256:%s"/"evidence":"sha256:%s"/g\n' "$old" "$new" >> "$tmp/changes"
        rm "$candidate.evidence/$old"
    fi
    [ ! -L "$candidate.evidence/$new" ] || exit 1
    printf '%s' "$cert" > "$candidate.evidence/$new"
done < "$tmp/records"
# Ofuda has no trailing LF. Preserve that exact canonical representation.
sed -f "$tmp/changes" "$released.ofuda" > "$tmp/replaced"
tr -d '\n' < "$tmp/replaced" > "$candidate.ofuda"
printf 'Generated and replayed %d direct witnesses, %d with different bytes.\n' "$count" "$changed"
"$tool" --package "$pkg" verify --unreviewed "$candidate.ofuda" "$candidate" --policy "$pkg/Kotowari.toml"
