#!/bin/sh
# Frame a standalone control with an explicit standard library closure.
# Only named sibling modules are visible. Keep the library under test out.
set -eu
root=$(CDPATH='' cd "$(dirname "$0")/../.." && pwd)
entry=${1:?expected main Makoto source}
src=$(dirname "$entry")
stage=${2:?expected a new staging directory}
shift 2
mkdir "$stage"

stage_module() {
    case "$2" in ''|*[!a-zA-Z_0-9]*) exit 2 ;; esac
    test -f "$1/$2.mkt"
    for ext in .mkt .spec.mkt .proof.mkt; do
        if [ -f "$1/$2$ext" ]; then
            sed 's/std::/__std_/g' "$1/$2$ext" > "$stage/$3$ext"
        fi
    done
}

# The seed's package resolver assigns these names to standard modules.
standard=''
while [ "${1:-}" != -- ]; do
    stage_module "$root/std" "$1" "__std_$1"
    echo "mod __std_$1;" >> "$stage/main.mkt"
    standard="$standard __std_$1"
    shift
done
shift
sed 's/std::/__std_/g' "$entry" >> "$stage/main.mkt"
for name do
    stage_module "$src" "$name" "$name"
done
# Each standard module name passed the check in stage_module.
sh "$root/toolchain/input.sh" "$stage" $standard "$@"
