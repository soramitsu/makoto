#!/usr/bin/env bash
# The copied commands work with their helpers and refuse a changed one.
# shellcheck source=count_sources.sh
source "$(dirname "$0")/count_sources.sh"
if [[ $# != 1 || ! -x $1/kamotsu || ! -x $1/makotoc ]]; then
    echo 'usage: tools_test.sh TOOLS' >&2
    exit 2
fi
tools=$(cd "$1" && pwd -P)
reservation_init
export XDG_CACHE_HOME=$work/cache
mkdir "$work/cache" "$work/package" "$work/package/src"
cat >"$work/package/Kamotsu.toml" <<'END'
[package]
name = "small"
version = "0.1.0"
edition = "2027"

[toolchain]
makoto = "0.2.0"
END
echo 'fn main() {}' >"$work/package/src/main.mkt"
emit() {
    local status=0
    "$work/tools/makotoc" emit-c "$work/package" >"$work/kernel.c" 2>"$work/log" || status=$?
    echo "$status"
}
expect() {
    local found
    found=$(emit)
    if [[ $found != "$2" ]]; then
        cat "$work/log" >&2
        echo "$1: status $found, expected $2" >&2
        exit 1
    fi
}

copy_tools "$tools" "$work/tools"
for tool in kamotsu makotoc; do cmp "$tools/$tool" "$work/tools/$tool"; done
diff -r "$tools/../libexec/makoto" "$work/libexec/makoto"
expect 'copied tools' 0
[[ -s $work/kernel.c ]] || { echo 'the copied tools wrote no C' >&2; exit 1; }
mv "$work/libexec/makoto/core-emit-c" "$work/helper"
{ cat "$work/helper"; printf x; } >"$work/libexec/makoto/core-emit-c"
chmod +x "$work/libexec/makoto/core-emit-c"
expect 'changed helper' 3
grep -F K0101 "$work/log" >/dev/null
[[ ! -s $work/kernel.c ]] || { echo 'a changed helper wrote C' >&2; exit 1; }
mv "$work/helper" "$work/libexec/makoto/core-emit-c"
expect 'restored helper' 0
mv "$work/libexec" "$work/away"
expect 'missing helpers' 3

# A recorded older pair has no helpers, and nothing is made up for it.
mkdir "$work/old" "$work/older"
echo compiler >"$work/old/kamotsu"
echo backend >"$work/old/makotoc"
copy_tools "$work/old" "$work/older/tools"
[[ ! -e $work/older/libexec ]] || { echo 'an older pair got helpers' >&2; exit 1; }
echo 'Copied tools work, and a changed or missing helper is refused'
