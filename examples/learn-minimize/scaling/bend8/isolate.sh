#!/bin/sh
# Produce one isolated timing library with only time_replay exported.
set -eu
if [ "$#" != 3 ]; then
    echo "usage: isolate.sh SEED OUTPUT horizon5|trough7|bend8|ridge6" >&2
    exit 2
fi
here=$(CDPATH='' cd "$(dirname "$0")/.." && pwd -P)
if [ -d "$here/archives" ]; then here=$(CDPATH='' cd "$here/archives" && pwd -P); fi
root=$(CDPATH='' cd "$here/../../.." && pwd -P)
seed=$1
output=$2
case $3 in
    horizon5|trough7|bend8|ridge6) revision=$(sh "$here/historical.sh" revision "$3") ;;
    *) echo "unknown isolated solver: $3" >&2; exit 2 ;;
esac
if [ -e "$output" ] || [ -L "$output" ]; then
    echo "refusing to replace $output" >&2
    exit 1
fi
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-isolate.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
modules='real point history line blocks regions schedule early later projection minimize'
for name in $modules; do cp "$root/toolchain/learn/$name.mkt" "$tmp/"; done
cp "$here/regions/previous.mkt" "$tmp/regions.mkt"
sed "s/^const REVISION: i64 = 0;$/const REVISION: i64 = $revision;/" \
    "$here/bend8/isolate.mkt" > "$tmp/main.mkt"
grep -qx "const REVISION: i64 = $revision;" "$tmp/main.mkt"
sh "$root/toolchain/maintainer/reference-input.sh" "$tmp/main.mkt" "$tmp/src" \
    binary64 bytes fs -- $modules > "$tmp/input"
"$seed" < "$tmp/input" > "$tmp/generated.c"

# Bind the seed's numbered symbol only if the complete signature matches.
entry=$(awk '
    /^m_u64 f_[0-9]+_isolated_replay\(m_mut v_cache\) \{$/ {
        name = $2
        sub(/\(.*/, "", name)
        count++
    }
    END { if (count != 1) exit 1; print name }
' "$tmp/generated.c") || { echo "unexpected isolated replay ABI" >&2; exit 1; }
case $(uname -s) in Darwin) shared=-dynamiclib ;; *) shared=-shared ;; esac
"${CC:-cc}" -std=c11 -O2 -fPIC "$shared" -fvisibility=hidden -fwrapv -fno-strict-aliasing \
    -Werror=return-type -Werror=incompatible-pointer-types -I "$tmp" \
    "-DMAKOTO_REPLAY=$entry" "$here/studies/load.c" -o "$output"
