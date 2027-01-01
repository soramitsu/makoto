#!/bin/sh
# Compare the test program with what the command answered before the port.
#   package_check.sh PROGRAM [NAME ...]
# PROGRAM is bin/learn-package of package_build.sh. Without names, every
# request of refused.txt and published.txt is made.
set -eu
if [ "$#" = 0 ]; then echo "usage: package_check.sh PROGRAM [NAME ...]" >&2; exit 2; fi
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
examples=$(CDPATH='' cd "$here/../../../examples" && pwd -P)
program=$(CDPATH='' cd "$(dirname "$1")" && pwd -P)/$(basename "$1")
shift
only=" $* "
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-packages.XXXXXXXX")
tmp=$(CDPATH='' cd "$tmp" && pwd -P)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
export HOME="$tmp/home" XDG_CACHE_HOME="$tmp/cache"
mkdir "$HOME"
awk -v out="$tmp" -f "$here/requests.awk" "$here/refused.txt" "$here/published.txt"
failed=0 passed=0
wrong() { echo "$name: $1" >&2; failed=$((failed+1)); }
for name in $(cat "$tmp/order"); do
    case "$only" in "  "|*" $name "*) ;; *) continue ;; esac
    dir=$tmp/$name
    read -r _ package item target status < "$dir/head"
    case "$package" in own/*) from=$here/packages/${package#own/} ;; *) from=$examples/learn-$package ;; esac
    mkdir "$dir/package"
    cp "$from/Kamotsu.toml" "$dir/package/"
    cp -R "$from/src" "$dir/package/src"
    for path in "$from"/*.json; do if [ -f "$path" ]; then cp "$path" "$dir/package/"; fi; done
    set -- --item "$item" --as "$target"
    options=
    if [ -f "$dir/options" ]; then options=$(sed "s| \.\./| $examples/|g" "$dir/options"); fi
    if [ -f "$dir/says" ]; then set -- "$@" --selection static --max-error 0; fi
    if [ -f "$dir/data.json" ]; then mv "$dir/data.json" "$dir/package/data.json"; set -- "$@" --inputs data.json; fi
    # The options have no spaces.
    # shellcheck disable=SC2086
    set -- "$@" $options
    got=0
    (cd "$dir/package" && exec "$program" "$@" --out "$dir/out") > "$dir/stdout" 2> "$dir/stderr" || got=$?
    before=$failed
    if [ "$got" != "$status" ]; then wrong "status $got instead of $status"; fi
    if [ -f "$dir/says" ]; then
        sed -n '/^error/p' "$dir/stderr" > "$dir/said"
        if ! cmp -s "$dir/says" "$dir/said"; then wrong "says $(head -c 300 "$dir/said")"; fi
        if [ -s "$dir/stdout" ]; then wrong "writes to the standard output"; fi
        if [ -e "$dir/out" ]; then wrong "leaves an output directory"; fi
    else
        sed "s|OUT\$|$dir/out|" "$here/published/$name.text" > "$dir/text"
        cmp "$dir/text" "$dir/stdout" || wrong "another text"
        cmp "$here/published/$name.json" "$dir/out/learn.json" || wrong "another report"
        (cd "$from" && find Kamotsu.toml src | LC_ALL=C sort) > "$dir/names"
        (cd "$dir/out" && find . -mindepth 1 | sed 's|^\./||' | grep -v '^learn.json$' | LC_ALL=C sort) > "$dir/found"
        cmp "$dir/names" "$dir/found" || wrong "other files"
        if [ -n "$(cd "$dir/out" && find . -mindepth 1 -type f ! -perm 644 -o -type d ! -perm 755)" ]; then wrong "other modes"; fi
    fi
    if [ "$failed" = "$before" ]; then passed=$((passed+1)); fi
    rm -rf "$dir/package" "$dir/out"
done
echo "Packages: $passed requests passed, $failed differences"
[ "$failed" = 0 ]
