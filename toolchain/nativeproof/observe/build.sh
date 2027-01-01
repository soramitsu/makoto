#!/bin/sh
# Build the observer of native proofs from the production modules.
#   build.sh NEW_PROGRAM
# A few modules are replaced by copies that also record what they compute
# (hooks.txt). MAKOTO_SEED names the compiler, OPTIMIZE the C compiler's flag.
set -eu
[ "$#" -eq 1 ] || { echo "usage: build.sh NEW_PROGRAM" >&2; exit 2; }
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd "$here/../../.." && pwd -P)
case $1 in /*) out=$1 ;; *) out=$PWD/$1 ;; esac
if [ -e "$out" ] || [ -L "$out" ]; then echo "build.sh: $out exists" >&2; exit 2; fi
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-observe.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
tmp=$(CDPATH='' cd "$tmp" && pwd -P)
changed=$(awk -v module=- -f "$here/hooks.awk" "$here/hooks.txt")
[ -n "$changed" ]
set --
for module in $changed; do
    case $module in np_*) part=nativeproof ;; ob_*) part=obligations ;; *) echo "build.sh: unknown module $module" >&2; exit 1 ;; esac
    awk -v module="$module" -f "$here/hooks.awk" "$here/hooks.txt" "$root/toolchain/$part/$module.mkt" > "$tmp/$module.mkt"
    # Their specifications and proofs stay the same.
    for kind in spec proof; do
        if [ -f "$root/toolchain/$part/$module.$kind.mkt" ]; then cp "$root/toolchain/$part/$module.$kind.mkt" "$tmp/"; fi
    done
    set -- "$@" "$module=$tmp/$module"
done
for module in po_watch po_json po_trace po_printer; do set -- "$@" "$module=$here/$module"; done
sh "$root/formal/lean/audit/NativeProof/production/build.sh" "$here/main.mkt" "$out" "$@"
