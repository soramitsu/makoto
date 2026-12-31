#!/bin/sh
# Assemble the pinned Makoto sources and repeat the full library proof survey.
#   sh survey.sh TREE [--prepare-from CHECKOUT] [--kamotsu PROVER]
#       [--slot WRAPPER] [--package PACKAGE]...
# TREE is an assembled Makoto root. --prepare-from makes it from the commit of a
# Makoto checkout that has all pinned commits of the libraries. --kamotsu is the
# frozen native prover and --slot a command that queues its runs. --package
# selects one path of survey.csv and can be repeated. BIN selects the Makoto tools.
set -eu
export LC_ALL=C
usage() {
    echo "usage: $0 TREE [--prepare-from CHECKOUT] [--kamotsu PROVER] [--slot WRAPPER] [--package PACKAGE]..." >&2
    [ "$#" -eq 0 ] || echo "$1" >&2
    exit 2
}
checkout=
kamotsu=
slot=
packages=
tree=
newline='
'
while [ "$#" -gt 0 ]; do
    case $1 in
        --prepare-from | --kamotsu | --slot | --package)
            if [ "$#" -lt 2 ] || [ -z "$2" ]; then usage; fi
            case $1 in
                --prepare-from) checkout=$2 ;;
                --kamotsu) kamotsu=$2 ;;
                --slot) slot=$2 ;;
                --package) packages=$packages$2$newline ;;
            esac
            shift 2
            ;;
        -* | '') usage ;;
        *)
            [ -z "$tree" ] || usage
            tree=$1
            shift
            ;;
    esac
done
[ -n "$tree" ] || usage
if [ -z "$kamotsu" ] && { [ -z "$checkout" ] || [ -n "$packages" ]; }; then
    usage "Supply --kamotsu for replay or --prepare-from for assembly."
fi
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
. "$here/common.sh"
"$work/tool" survey "$here/inventory.json" "$here/survey.csv" > "$work/packages"
if [ -n "$packages" ]; then
    printf %s "$packages" | awk '!seen[$0]++' > "$work/wanted"
    while IFS= read -r name; do
        grep -Fqx -e "$name" "$work/packages" || fail "$name is not a package of the survey."
    done < "$work/wanted"
    mv "$work/wanted" "$work/packages"
fi

if [ -n "$checkout" ]; then
    checkout=$(CDPATH='' cd "$checkout" && pwd -P)
    stage_for "$tree"
    export_tree "$checkout" "$stage/makoto" HEAD libraries examples/norito std
    libraries=$stage/makoto/libraries
    # port-pins also checks that every port has a pin with its revision and the
    # recorded patch.
    "$bin/makoto-package" source-pins "$libraries/sources.toml" > "$work/pins"
    "$bin/makoto-package" port-pins "$libraries/sources.toml" "$libraries/patches" > "$work/ports"
    while read -r name revision expected; do
        source=$checkout/libraries/$name
        [ -e "$source/.git" ] || fail "Missing independent checkout $source"
        port=$(awk -v name="$name" '$1 == name { print $3 }' "$work/ports")
        export_tree "$source" "$libraries/$name" "$revision"
        "$bin/makoto-package" verify-tree "$libraries/$name" "$expected" > /dev/null ||
            fail "Wrong source digest for $name"
        port_pin "$libraries/$name" "$revision" "${port:--}" "$libraries/patches"
    done < "$work/pins"
    if [ -e "$tree" ] || [ -L "$tree" ]; then fail "Choose a new destination, $tree exists."; fi
    mv "$stage/makoto" "$tree"
    echo "Prepared $tree"
fi
if [ -n "$kamotsu" ]; then
    tree=$(CDPATH='' cd "$tree" && pwd -P)
    freeze "$kamotsu"
    while IFS= read -r name; do
        replay "$name" "$tree/$name" package "$here/inventory.json" "$here/survey.csv"
    done < "$work/packages"
    unchanged
    echo "$(wc -l < "$work/packages" | tr -d ' ') packages, $total replayed including repeated dependencies"
fi
