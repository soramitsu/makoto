#!/bin/sh
# Copy the pinned libraries to a new directory and optionally replay their drivers.
#   sh verify.sh LIBRARIES OUTPUT [--ports DIRECTORY] [--kamotsu PROVER]
#       [--slot WRAPPER] [--package DRIVER]...
# LIBRARIES has the Git checkouts of the libraries or exports with their port
# patches applied. The patches for checkouts are in --ports, by default
# LIBRARIES/patches. --kamotsu is the frozen native prover and --slot a command
# that queues its runs. --package selects a driver and can be repeated.
# BIN selects the Makoto tools.
set -eu
export LC_ALL=C
usage() {
    echo "usage: $0 LIBRARIES OUTPUT [--ports DIRECTORY] [--kamotsu PROVER] [--slot WRAPPER] [--package DRIVER]..." >&2
    exit 2
}
ports=
kamotsu=
slot=
packages=
libraries=
output=
newline='
'
while [ "$#" -gt 0 ]; do
    case $1 in
        --ports | --kamotsu | --slot | --package)
            if [ "$#" -lt 2 ] || [ -z "$2" ]; then usage; fi
            case $1 in
                --ports) ports=$2 ;;
                --kamotsu) kamotsu=$2 ;;
                --slot) slot=$2 ;;
                --package) packages=$packages$2$newline ;;
            esac
            shift 2
            ;;
        -* | '') usage ;;
        *)
            if [ -z "$libraries" ]; then libraries=$1; elif [ -z "$output" ]; then output=$1; else usage; fi
            shift
            ;;
    esac
done
[ -n "$output" ] || usage
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
. "$here/common.sh"
inventory=$here/inventory.json
"$work/tool" drivers "$inventory" > "$work/recorded"
cut -d ' ' -f 1 "$work/recorded" > "$work/drivers"
"$work/tool" libraries "$inventory" > "$work/libraries"
if [ -n "$packages" ]; then
    [ -n "$kamotsu" ] || fail "Select known drivers and a prover."
    printf %s "$packages" | awk '!seen[$0]++' > "$work/wanted"
    while IFS= read -r name; do
        grep -Fqx -e "$name" "$work/drivers" || fail "$name is not a known driver."
    done < "$work/wanted"
    mv "$work/wanted" "$work/drivers"
fi
libraries=$(CDPATH='' cd "$libraries" && pwd -P)
ports=${ports:-$libraries/patches}
[ ! -d "$ports" ] || ports=$(CDPATH='' cd "$ports" && pwd -P)

# The output must not be in the libraries, also if its parents are new.
outside() {
    case $1/ in "$libraries"/*) fail "Keep the output outside the libraries." ;; esac
}
known=$output
while [ ! -d "$known" ]; do known=$(dirname "$known"); done
outside "$(CDPATH='' cd "$known" && pwd -P)"
stage_for "$output"
outside "$parent"
mkdir "$stage/libraries"
while read -r name revision port patch before after; do
    source=$libraries/$name
    folder=$stage/libraries/$name
    archive=false
    if [ "$revision" != - ] && [ -e "$source/.git" ]; then
        archive=true
        export_tree "$source" "$folder" "$revision"
        port_pin "$folder" "$revision" "$port" "$ports"
    else
        if [ ! -d "$source" ] || [ -L "$source" ]; then fail "Missing library $source"; fi
        [ ! -e "$source/.git" ] || fail "Expected an exported directory in $source"
        cp -RP "$source" "$folder"
    fi
    actual=$("$bin/makoto-package" tree "$folder")
    # Only the exports from before the repair need the driver patch. A commit
    # must have the repaired drivers.
    if [ "$archive" = false ] && [ "$patch" != - ] && [ "$actual" = "$before" ]; then
        patch_copy "$folder" "$here/patches/$name.patch" "$patch" error
        actual=$("$bin/makoto-package" tree "$folder")
    fi
    [ "$after" != - ] || after=$before
    [ "$actual" = "$after" ] || fail "The input digest of $name differs."
done < "$work/libraries"
if [ -e "$output" ] || [ -L "$output" ]; then fail "Choose a new destination, $output exists."; fi
mv "$stage/libraries" "$output"
output=$(CDPATH='' cd "$output" && pwd -P)
echo "Prepared $(wc -l < "$work/libraries" | tr -d ' ') libraries under $output"
if [ -n "$kamotsu" ]; then
    freeze "$kamotsu"
    if [ "$frozen" != "$("$work/tool" compiler "$inventory")" ]; then
        echo "Using a different compiler build from the recorded run"
    fi
    while IFS= read -r name; do
        replay "$name" "$output/$name" report "$inventory"
    done < "$work/drivers"
    unchanged
    echo "$(wc -l < "$work/drivers" | tr -d ' ') programs, $total replayed including repeated dependencies"
fi
