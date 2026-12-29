#!/bin/sh
# Authenticate read_word with the independent Core verifier. The image,
# Core and proof checker below all use the same private input snapshots.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
usage() {
    echo 'usage: length_read.sh ARTIFACT CORE --output DIR'
}
bad() { usage >&2; exit 2; }
image='' core='' out=''
while [ "$#" -gt 0 ]; do
    case "$1" in
        -h|--help) usage; exit 0 ;;
        --output) test "$#" -ge 2 || bad; shift; out=$1 ;;
        --output=*) out=${1#*=} ;;
        -*) bad ;;
        *) if [ -z "$image" ]; then image=$1
           elif [ -z "$core" ]; then core=$1
           else bad
           fi ;;
    esac
    shift
done
test -n "$image" && test -n "$core" && test -n "$out" || bad
temp=$(mktemp -d "${TMPDIR:-/tmp}/length-read.XXXXXXXX")
trap 'rm -rf "$temp"' EXIT
trap 'exit 1' HUP INT TERM
temp=$(CDPATH='' cd -- "$temp" && pwd)
cp "$image" "$temp/program"
cp "$core" "$temp/core"
mkdir -p "$out"
out=$(CDPATH='' cd -- "$out" && pwd)
"${PYTHON:-python3}" -B "$here/core_verify.py" --core "$temp/core" --object "$temp/program" \
    --only payload::read_word --output "$out/dependency"
for package in image core_tables length_read; do
    mkdir "$temp/$package"
    cp -R "$here/$package/Kamotsu.toml" "$here/$package/src" "$temp/$package/"
    "${KAMOTSU:-kamotsu}" --package "$temp/$package" build >&2
done
"$temp/image/target/debug/image" ranges "$temp/program" "$temp/core" > "$temp/ranges"
"$temp/core_tables/target/debug/core_tables" select "$temp/core" "$here/length_read/core.json" \
    "$temp/ranges" "$temp/program" > "$temp/selection"
"$temp/length_read/target/debug/length_read" --cli "$temp/selection" "$here/LengthRead.lean.inc" > "$temp/observation"
src=$out/LengthReadCandidate.lean
sed '1d' "$temp/observation" > "$src"
cd "$here/../lean"
export LEAN_PATH="$out:$PWD/.lake/build/lib/lean"
lake env lean -DwarningAsError=true -R "$out" -o "$out/LengthReadCandidate.olean" "$src"
lake env leanchecker LengthReadCandidate
sed -n '1p' "$temp/observation"
