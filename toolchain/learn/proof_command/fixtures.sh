#!/bin/sh
# Compile the first source for each named comparison into TMP/NAME.core.
# With --claims, compile each distinct revision and write the comparison list.
# The shared splitter applies the same edits used by compare_command/cases.sh.
set -eu
[ "$#" -ge 3 ] || { echo 'usage: fixtures.sh TMP MAKOTOC NAME ...' >&2; exit 2; }
tmp=$1 front=$2
shift 2
root=$(CDPATH='' cd "$(dirname "$0")/../../.." && pwd -P)
compare=$root/toolchain/learn/compare_command
work=$(mktemp -d "$tmp/fixtures.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
mkdir "$work/cases" "$work/p" "$work/p/src" "$work/std"
cp "$root/std/intrinsics.spec.mkt" "$work/std/"
awk -v dir="$work/cases" -f "$compare/cases.awk" "$compare/cases.txt"
cat > "$work/p/Kamotsu.toml" <<'END'
[package]
name = "compared"
version = "0.1.0"
edition = "2027"
[toolchain]
makoto = "0.2.0"
proof_profile = "makoto-linear/4"
[capabilities]
alloc = true
END
compile() {
    cp "$work/cases/$at.mkt" "$work/p/src/main.mkt"
    "$front" emit-core --std "$work/std" "$work/p" > "$work/emitted" 2> "$work/diagnostics" || {
        echo "front end refused $name" >&2
        cat "$work/diagnostics" >&2
        exit 1
    }
    mv "$work/emitted" "$tmp/$1.core"
}
if [ "$1" = --claims ]; then
    shift
    # A typo in a filter should fail even if another name matched.
    awk -v wanted="$*" '
        BEGIN { n = split(wanted, names); for (i=1; i<=n; i++) use[names[i]]=1 }
        !n || ($2 in use) { print; seen[$2]=1 }
        END { for (name in use) if (!(name in seen)) exit 1 }
    ' "$work/cases/list" > "$tmp/list" || { echo "unknown comparison among $*" >&2; exit 2; }
    test -s "$tmp/list"
    awk '!seen[$1]++ {print $1, $2}' "$tmp/list" > "$work/unique"
    while read -r at name; do compile "$at" </dev/null; done < "$work/unique"
    exit 0
fi
for name do
    case $name in ''|*[!a-zA-Z0-9_]*) echo "invalid fixture name $name" >&2; exit 2 ;; esac
    at=$(awk -v name="$name" '$2 == name {print $1; exit}' "$work/cases/list")
    [ -n "$at" ] || { echo "no comparison named $name" >&2; exit 1; }
    compile "$name"
done
